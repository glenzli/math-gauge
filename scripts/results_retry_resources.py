"""Project adopted and retry-inclusive resources from audited per-task adjustments."""

from collections import defaultdict
from decimal import Decimal
from math import fsum


EDITION = "1.4.1"
SCOPES = ("total", "directed", "open")
ATTEMPT_LIMITS = {"directed": 2, "open": 1}
BILLABLE = ("uncached_input_tokens", "cached_input_tokens", "cache_write_input_tokens", "output_tokens")
SCHEMA = "math-gauge.retry-resources/v1"


def eligible_previous_attempt(slot):
    """Return the one preceding attempt allowed by this edition's resource policy."""
    return slot["previous"] if ATTEMPT_LIMITS[slot["scope"]] == 2 else None


def _amount(base, parts, key):
    if base is None:
        return None
    corrected = Decimal(str(base)) + sum(
        sign * Decimal(str(record[key])) for sign, record in parts if record[key] is not None)
    if corrected < -Decimal("0.00000001"):
        raise ValueError("Retry reconciliation would make resource use negative")
    return float(max(corrected, 0))


def _usage(base, parts, gaps):
    counts = [(sign, row["usage"]) for sign, row in parts if row["usage"] is not None]
    fresh = {key: base[key] + sum(sign * row[key] for sign, row in counts) for key in BILLABLE}
    if min(fresh.values()) < 0:
        raise ValueError("Retry reconciliation would make token counts negative")
    reasoning = base.get("reasoning_output_tokens")
    if reasoning is not None and all(row.get("reasoning_output_tokens") is not None for _, row in counts):
        reasoning += sum(sign * row["reasoning_output_tokens"] for sign, row in counts)
    else:
        reasoning = None
    usage = dict(base, **fresh, total_tokens=sum(fresh.values()), reasoning_output_tokens=reasoning,
                 complete=base["complete"] and not gaps)
    if base["complete"] and gaps and all(row.get("usage_tail_only") for row in gaps):
        usage["display_recorded_total"] = True
    return usage


def _timing(summary, adjustments):
    known = fsum(row["seconds"] for row in adjustments if row["seconds"] is not None)
    missing = any(row["seconds"] is None or row.get("timing_complete") is False for row in adjustments)
    mean = summary["mean_seconds"]
    if mean is not None:
        mean += known / summary["timed"]
    complete = summary["complete_mean_seconds"] is not None and not missing
    return dict(summary, mean_seconds=mean, complete_mean_seconds=mean if complete else None,
                retry_clock_complete=not missing)


def _project_scope(base_cost, base_usage, base_time, components, slots, include):
    additions = [(slot["timed"], row) for slot in slots for row in slot["adopted_corrections"]]
    if include:
        additions.extend((slot["timed"], retry) for slot in slots
                         if (retry := eligible_previous_attempt(slot)) is not None)
    deductions = [row for slot in slots for row in slot["already_in_bill"]]
    parts = [(1, row) for _, row in additions] + [(-1, row) for row in deductions]
    usage_gaps = [row for _, row in additions if not row["usage_complete"]]
    price_missing = bool(usage_gaps) or any(row["usd"] is None for _, row in additions)
    cost = {key: base_cost.get(key) for key in ("total_usd", "known_usd", "estimate_range_usd", "status")}
    cost.update(total_usd=_amount(cost["total_usd"], parts, "usd"),
                known_usd=_amount(cost["known_usd"], parts, "known_usd"))
    if price_missing and cost["status"] == "observed":
        cost["status"] = "estimated"
    usage = None if base_usage is None else _usage(base_usage, parts, usage_gaps)
    time = _timing(base_time, [row for timed, row in additions if timed])
    if components is not None and all(row["components"] is not None for _, row in parts):
        components = {key: _amount(components[key], [(sign, row["components"]) for sign, row in parts], key)
                      for key in BILLABLE}
    else:
        components = None
    return dict(cost=cost, usage=usage, timing=time, cost_components=components)


def project_retry_resources(cost, timing, entries):
    """Keep all task weights fixed and expose only model-level resource totals."""
    if cost["benchmark_version"] != EDITION or timing["benchmark_version"] != EDITION:
        raise ValueError("Retry accounting requires the same fixed edition")
    costs = {row["model_id"]: row for row in cost["models"]}
    clocks = {row["id"]: row["summaries"] for row in timing["models"]}
    usages = cost["token_reference"]["models"]
    comparison = cost["resource_comparison"]["models"]
    groups = defaultdict(list)
    seen = set()
    for entry in entries:
        mid, case = entry["model_id"], entry["case_id"]
        if (mid, case) in seen or mid not in costs or entry["scope"] not in ATTEMPT_LIMITS:
            raise ValueError("Retry entries must bind distinct model and task pairs")
        if any(row["usd"] is None or row["usage"] is None for row in entry["already_in_bill"]):
            raise ValueError("Only bound, recorded amounts can be removed from the baseline")
        seen.add((mid, case))
        groups[mid].append(entry)
    models = {}
    for mid, slots in groups.items():
        variants = {}
        for mode, include in (("adopted", False), ("with_retries", True)):
            variants[mode] = {}
            for scope in SCOPES:
                selected = slots if scope == "total" else [row for row in slots if row["scope"] == scope]
                resource = costs[mid] if scope == "total" else costs[mid]["cost_breakdown"][scope]
                variants[mode][scope] = _project_scope(resource, usages.get(mid, {}).get(scope),
                    clocks[mid][scope], comparison.get(mid, {}).get("cost_components", {}).get(scope),
                    selected, include)
        models[mid] = variants
    return dict(schema=SCHEMA, edition=EDITION, attempt_limits=ATTEMPT_LIMITS.copy(), models=models)
