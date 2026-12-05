"""Estimate the thinking index on tasks with verifiable solutions."""

from math import fsum, isfinite
from statistics import median


SCHEMA = "math-gauge.reasoning-comparison/v4"
EDITION = "1.4.1"
OUTPUT_WEIGHTS = {"rmc": 75, "smc": 25}
EFFORT_WEIGHTS = {"time": 2, "tokens": 1}
DIRECTED_CATEGORIES = ("written", "lean", "research")


def _number(value):
    return type(value) in (float, int) and isfinite(value)


def score_summaries(model):
    return {
        "rmc": model["retry"]["combined"]["metrics"],
        "smc": model["strict"]["nonlogical_retry_3"]["metrics"],
    }


def _directed_score(metrics, weights, *, minimum):
    scores = [metrics[category]["exact"] for category in DIRECTED_CATEGORIES]
    if any(value is None for value in scores):
        return None
    if any(not _number(value) or not minimum - 1e-8 <= value <= 100 + 1e-8 for value in scores):
        raise ValueError("The selected score is outside its mathematical range")
    score = fsum(score * weight for score, weight in zip(scores, weights, strict=True))
    return min(100, max(minimum, score / sum(weights)))


def _directed_rows(models, weights, clocks, usage, timed_items):
    rows = {}
    for mid, model in models.items():
        clock = clocks[mid]["directed"]
        if clock["planned"] != timed_items:
            raise ValueError("Clock sample size differs from the declared comparison group")
        seconds = clock["complete_mean_seconds"]
        tokens = usage.get(mid, {}).get("directed", {})
        total = tokens.get("total_tokens")
        complete = tokens.get("complete")
        if type(complete) is not bool or not _number(seconds) or seconds <= 0 or type(total) is not int or total <= 0:
            continue
        scores = score_summaries(model)
        rmc = _directed_score(scores["rmc"], weights, minimum=-100)
        smc = _directed_score(scores["smc"], weights, minimum=0)
        if rmc is None or smc is None:
            continue
        rows[mid] = dict(mean_seconds=seconds, total_tokens=total, rmc=rmc, smc=smc, usage_complete=complete)
    return rows


def _include_solved_open(rows, proof, *, timed_items, directed_weight, open_weight):
    if proof is None or not rows or not rows.keys() <= proof["models"].keys():
        return None
    if proof["edition"] != EDITION or not isinstance(proof["case_id"], str) or not proof["case_id"]:
        raise ValueError("The open proof must be an identified problem in this edition")
    cases = {mid: proof["models"][mid] for mid in rows}
    if not all(case["usage_complete"] for case in cases.values()) or not any(case["smc"] == 100 for case in cases.values()):
        return None
    weight = directed_weight + open_weight
    for mid, row in rows.items():
        case = cases[mid]
        if (case["usage_complete"] is not True or not _number(case["seconds"]) or case["seconds"] <= 0
                or type(case["total_tokens"]) is not int or case["total_tokens"] <= 0
                or not _number(case["rmc"]) or not -100 <= case["rmc"] <= 100
                or type(case["smc"]) not in (int, float) or case["smc"] not in (0, 100)):
            raise ValueError("Every included open-proof observation needs a valid clock, usage and judgment")
        row["mean_seconds"] = (row["mean_seconds"] * timed_items + case["seconds"]) / (timed_items + 1)
        row["total_tokens"] += case["total_tokens"]
        for mode in OUTPUT_WEIGHTS:
            row[mode] = (row[mode] * directed_weight + case[mode] * open_weight) / weight
    return proof["case_id"]


def _calculate_index(rows):
    reference = [row for row in rows.values() if row["usage_complete"] and row.get("timing_complete", True)]
    if not reference:
        return None

    time_reference = median(row["mean_seconds"] for row in reference)
    token_reference = median(row["total_tokens"] for row in reference)
    weight_sum = sum(EFFORT_WEIGHTS.values())
    time_power = EFFORT_WEIGHTS["time"] / weight_sum
    token_power = EFFORT_WEIGHTS["tokens"] / weight_sum
    for row in rows.values():
        earned = fsum(OUTPUT_WEIGHTS[mode] * row[mode] for mode in OUTPUT_WEIGHTS) / 100
        row["output_credit"] = min(100, max(0, earned))
        relative_time = row["mean_seconds"] / time_reference
        relative_tokens = row["total_tokens"] / token_reference
        effort = relative_time ** time_power * relative_tokens ** token_power
        row["index"] = effort * (100 - row["output_credit"])
    return dict(mean_seconds=time_reference, total_tokens=token_reference)


def _cap_receipts(events, models, solved_case, *, include_earlier_open):
    fields = ("model_id", "limit_tokens", "elapsed_seconds", "selected_attempt")
    projected = []
    for event in events:
        limit = event["limit_tokens"]
        clock = event["elapsed_seconds"]
        if limit is not None and (type(limit) is not int or limit <= 0):
            raise ValueError("A known generation cap must be positive")
        if not _number(clock) or clock <= 0:
            raise ValueError("A confirmed cap must have an observed attempt clock")
        if (event["model_id"] not in models or event["scope"] not in ("directed", "open")
                or type(event["selected_attempt"]) is not bool):
            raise ValueError("Invalid adopted attempt or task group in the cap evidence")
        if event["scope"] == "directed" or (event["case_id"] == solved_case and
                                              (event["selected_attempt"] or include_earlier_open)):
            projected.append({key: event[key] for key in fields})
    return projected


def project_reasoning_comparison(*, home, confirmed_caps, solved_open_proof=None,
                                 collection_adjustments=None, retry_adjustments=None):
    """Apply verified attempt resources to the fixed sample before normalizing effort."""
    if collection_adjustments is not None and retry_adjustments is not None:
        raise ValueError("Use one attempt basis for the thinking index")
    data = home["data"]
    supplemental = home["supplemental"]
    timing = supplemental["timing-reference-data"]
    token_reference = supplemental["cost-reference-data"]["token_reference"]
    if (home["edition"], data["benchmark_version"], timing["benchmark_version"], token_reference["edition"]) != (EDITION,) * 4:
        raise ValueError("The time, score and token summaries must use the same edition")
    models = {row["id"]: row for row in data["models"]}
    clocks = {row["id"]: row["summaries"] for row in timing["models"]}
    if not set(models) <= set(clocks):
        raise ValueError("Every listed model needs a timing summary")
    weights = data["active_score"]["active_weights"]
    directed_weights = [weights[category] for category in DIRECTED_CATEGORIES]
    timed_items = timing["sample_counts"]["directed"]
    rows = _directed_rows(models, directed_weights, clocks, token_reference["models"], timed_items)
    open_weight = weights["open_problems"] / timing["sample_counts"]["open_proofs"]
    solved_case = _include_solved_open(rows, solved_open_proof, timed_items=timed_items,
        directed_weight=sum(directed_weights), open_weight=open_weight)
    sampled_items = timed_items + int(solved_case is not None)
    adjustments = retry_adjustments if retry_adjustments is not None else collection_adjustments
    for mid, adjustment in (adjustments or {}).items():
        seconds = adjustment["sample_seconds_delta"]
        tokens = adjustment["total_tokens_delta"]
        if mid not in rows or not _number(seconds) or type(tokens) is not int:
            raise ValueError("Collection adjustments require a comparable model and verified resource deltas")
        row = rows[mid]
        row["mean_seconds"] += seconds / sampled_items
        row["total_tokens"] += tokens
        if retry_adjustments is not None:
            row["usage_complete"] = row["usage_complete"] and adjustment["usage_complete"]
            row["timing_complete"] = adjustment["timing_complete"]
        if row["mean_seconds"] <= 0 or row["total_tokens"] <= 0:
            raise ValueError("Collection adjustments must leave positive time and usage totals")
    reference = _calculate_index(rows)
    comparison = {
        "schema": SCHEMA,
        "edition": EDITION,
        "formula": "weighted-relative-time-and-total-tokens-times-unearned-rmc-smc",
        "output_weights": OUTPUT_WEIGHTS,
        "effort_weights": EFFORT_WEIGHTS,
        "sample": {"directed_timing_items": timed_items, "solved_open_proofs": int(solved_case is not None),
                   "open_proof_weight": open_weight if solved_case else 0},
        "reference": reference,
        "models": rows if reference is not None else {},
        "confirmed_output_caps": _cap_receipts(confirmed_caps, models, solved_case,
            include_earlier_open=retry_adjustments is None),
    }
    if retry_adjustments is not None:
        comparison["collection_basis"] = "directed-retries-and-adopted-open"
    elif collection_adjustments is not None:
        comparison["collection_basis"] = "last-timeout-and-collection"
    return comparison
