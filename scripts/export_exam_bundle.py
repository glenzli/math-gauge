#!/usr/bin/env python3
"""Assemble the 1.4.1 operator ZIPs from the sealed 1.4.0 exam snapshots."""

import argparse
from collections import Counter
from io import BytesIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))

from scripts import exam_operator as exam

SOURCE_EDITION = "1.4.0"
SOURCE_SHA256 = "873de6cf0556140aa83bd65118fc048a6045e461534495fa4fa437faffcc0ae3"
VOLUME_NAMES = {key: f"MathGauge-{exam.EDITION}-{key.title()}.zip" for key in exam.COUNTS}
FULL_NAME = f"MathGauge-{exam.EDITION}-Full-Exam.zip"
PUBLIC_NAME = f"MathGauge-{exam.EDITION}-Public-Exam.zip"


def zip_bytes(files):
    buffer = BytesIO()
    with ZipFile(buffer, "w", compression=ZIP_DEFLATED, compresslevel=6) as archive:
        for name, body in sorted(files.items()):
            exam.relative(name)
            info = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100600 << 16
            archive.writestr(info, body, compress_type=ZIP_DEFLATED, compresslevel=6)
    return buffer.getvalue()


def add_checksums(files):
    return {**files, exam.CHECKSUMS_PATH: exam.checksums(files)}


def source_volumes(source):
    raw = source.read_bytes()
    exam.require(exam.descriptor(raw)["sha256"] == SOURCE_SHA256, "Source does not match the sealed 1.4.0 full exam")
    members = exam.read_zip(raw)
    dispatch = json.loads(members[exam.DISPATCH_PATH])
    exam.require(dispatch["edition"] == SOURCE_EDITION and set(dispatch["archives"]) == set(exam.COUNTS),
                 "Wrong source edition or incomplete source bundle")
    exam.require(members[exam.CHECKSUMS_PATH] == exam.checksums(
        {name: raw for name, raw in members.items() if name != exam.CHECKSUMS_PATH}), "Source checksum list changed")
    volumes = {}
    for visibility, ref in dispatch["archives"].items():
        volume = members[ref["path"]]
        exam.require(ref == {"path": ref["path"], **exam.descriptor(volume)}, f"Changed source volume: {visibility}")
        volumes[visibility] = exam.read_zip(volume)
    return dispatch, members, volumes


def repack_volume(files, visibility, policy, policy_sha):
    original = exam.read_manifest(files, visibility, SOURCE_EDITION)
    exam.validate_slots(original["tasks"], original["slots"], files, visibility)
    slots = []
    for slot in original["slots"]:
        retries = exam.timeout_retries(policy, slot)
        slots.append({**slot, "attempt_policy": "open-proof" if slot["group"] == "open_proof" else "ordinary",
                      "timeout_retries": retries, "effective_attempts_max": policy["effective_attempts"]["max_per_slot"]})
    updated = {name: raw for name, raw in files.items() if name not in {"manifest.json", exam.CHECKSUMS_PATH}}
    updated["README.zh.md"] = updated["README.zh.md"].replace(SOURCE_EDITION.encode(), exam.EDITION.encode(), 1)
    manifest = {**original, "schema": "math-gauge.exam-distribution-snapshot/v2", "edition": exam.EDITION,
                "source_edition": SOURCE_EDITION, "execution_policy_sha256": policy_sha,
                "slots": slots, "files": {name: exam.descriptor(raw) for name, raw in updated.items()}}
    updated["manifest.json"] = exam.json_bytes(manifest)
    return manifest, zip_bytes(add_checksums(updated))


def operator_files(root, original):
    policy = (root / "protocol/exam-execution-policy-v1.4.1.json").read_bytes()
    return {
        "START-HERE.zh.md": (root / "docs/exam-guide-v1.4.1.md").read_bytes(),
        "exam.py": (root / "scripts/exam_operator.py").read_bytes(),
        exam.POLICY_PATH: policy,
        "operator/run-record.template.json": (root / "protocol/exam-run-record-v1.4.1.template.json").read_bytes(),
        **{name: original[name] for name in ("operator/neutral/standards.md", "operator/neutral/invitation.md")},
    }


def operator_archive(common, old_dispatch, manifests, archives, *, complete):
    visibility = ("public", "private") if complete else ("public",)
    policy = {"path": exam.POLICY_PATH, **exam.descriptor(common[exam.POLICY_PATH])}
    neutral = old_dispatch["eligible_neutral_continuation"]
    allowed_neutral = {row["id"] for key in visibility for row in manifests[key]["tasks"]
                       if row["neutral_continuation_eligible"]}
    counts = old_dispatch["counts"] if complete else {"tasks": exam.COUNTS["public"][0],
                                                       "fixed_deliveries": exam.COUNTS["public"][1]}
    coverage = {"scope": "complete" if complete else "public", "counts": counts}
    provenance = ({"source_full_exam_sha256": SOURCE_SHA256, "source_bindings": old_dispatch["source_bindings"],
                   "source_revisions": old_dispatch["source_revisions"]} if complete else
                  {"source_public_volume": old_dispatch["archives"]["public"],
                   "source_revisions": {"public": old_dispatch["source_revisions"]["public"]}})
    volumes = {VOLUME_NAMES[key]: archives[key] for key in visibility}
    dispatch = {"schema": "math-gauge.exam-operator-snapshot/v2", "edition": exam.EDITION, "source_edition": SOURCE_EDITION,
                "execution_policy": policy, **coverage, **provenance,
                "overall_weights_percent": old_dispatch["overall_weights_percent"],
                "eligible_neutral_continuation": {**neutral, "task_ids": [key for key in neutral["task_ids"] if key in allowed_neutral]},
                "archives": {key: {"path": VOLUME_NAMES[key], **exam.descriptor(archives[key])} for key in visibility}}
    if complete:
        dispatch["open_proof_points_each"] = old_dispatch["open_proof_points_each"]
    return zip_bytes(add_checksums({**common, **volumes, exam.DISPATCH_PATH: exam.json_bytes(dispatch)}))


def build(source, out, root=ROOT):
    source = source.resolve(strict=True)
    out = out.absolute()
    exam.require(not out.exists() and not out.is_symlink() and out.parent.is_dir(), "Use a new output directory")
    dispatch, legacy, input_volumes = source_volumes(source)
    common = operator_files(root, legacy)
    policy_raw = common[exam.POLICY_PATH]
    policy = json.loads(policy_raw)
    exam.require(policy["edition"] == exam.EDITION and policy["score_source_edition"] == SOURCE_EDITION,
                 "Unexpected assessment policy source")
    policy_sha = exam.descriptor(policy_raw)["sha256"]
    manifests, volumes = {}, {}
    for visibility, files in input_volumes.items():
        manifests[visibility], volumes[visibility] = repack_volume(files, visibility, policy, policy_sha)
    slots = [slot for manifest in manifests.values() for slot in manifest["slots"]]
    exam.require(Counter(slot["budget_seconds"] for slot in slots) == {2700: 31, 5400: 7, 10800: 12}
                 and sum(slot["group"] == "open_proof" for slot in slots) == 5, "Exam slot allocation changed")

    packages = {FULL_NAME: operator_archive(common, dispatch, manifests, volumes, complete=True),
                PUBLIC_NAME: operator_archive(common, dispatch, manifests, volumes, complete=False)}
    with TemporaryDirectory(dir=out.parent, prefix=".math-gauge-exam-") as scratch:
        directory = Path(scratch)
        ready = directory / "ready"
        ready.mkdir(mode=0o700)
        for name, raw in add_checksums(packages).items():
            path = ready / name
            path.write_bytes(raw)
            path.chmod(0o600)
        for i, raw in enumerate(packages.values()):
            unpacked = directory / str(i)
            for name, body in exam.read_zip(raw).items():
                path = unpacked / exam.relative(name)
                path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                path.write_bytes(body)
            exam.load_package(unpacked)
        ready.rename(out)
    return {name: exam.descriptor(raw) for name, raw in packages.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="The sealed 1.4.0 full operator ZIP")
    parser.add_argument("--out", type=Path, required=True, help="New local directory for both deliverables")
    args = parser.parse_args()
    try:
        result = build(args.source, args.out)
    except (ValueError, OSError, KeyError, TypeError, BadZipFile) as error:
        parser.exit(1, f"Exam export: {error}\n")
    print(exam.json_bytes(result).decode(), end="")


if __name__ == "__main__":
    main()
