"""Versioned fixed-denominator aggregation of separately validated review evidence."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
import math
from pathlib import Path

from .benchmarks import (ATTEMPTS, COMPONENTS, component_ids, identity, independent_attempts,
                         reliability_schedule, scoring_policy, validate_assessment_policy, validate_plan)
from .case_selection import assessment_family, selected_assessment_cases
from .theorem_extension import validate_inputs as validate_extension_inputs
from .case_selection import selected_current_cases
from .background_check import validate_inputs as validate_background_inputs
from .written_additions import validate_inputs as validate_written_additions_inputs
from .written_replacements import validate_inputs as validate_written_replacement_inputs
from .manuscript_completion import validate_inputs as validate_manuscript_inputs
from . import claim_penalties, submission_evidence
from .execution import now
from .execution_policy import execution_condition
from .execution_policy import (declared_case_context, declared_case_timeout_seconds,
                               validate_context_policy)

UNKNOWN = (Fraction(0), Fraction(1), None)


def score_first_submission(outcomes, *, planned):
    """Count on-budget first finals across the complete delivery plan."""
    if planned <= 0 or len(outcomes) != planned or any(
        value is not True and value is not False and value is not None for value in outcomes
    ):
        raise ValueError('First-submission rate requires one tri-state outcome per planned delivery')
    successful = outcomes.count(True)
    unknown = outcomes.count(None)
    lower = float(Fraction(100 * successful, planned))
    upper = float(Fraction(100 * (successful + unknown), planned))
    return dict(successful=successful, unknown=unknown, planned=planned,
                lower=lower, upper=upper, exact=lower if not unknown else None)


def score_fixed_route_similarity(task_goals):
    """Compare calibrated routes, keeping each task and goal in its planned denominator."""
    if not task_goals or any(not goals for goals in task_goals):
        raise ValueError('Route similarity requires a nonempty fixed task and goal sample')
    scores = []
    observed_tasks = observed_goals = 0
    for goals in task_goals:
        compared = [(left, right) for left, right in goals if left is not None and right is not None]
        observed_tasks += bool(compared)
        observed_goals += len(compared)
        # An exact route match earns 1 and a common mechanism with a different variant earns 1/2.
        credit = sum(2 if left == right else int(left[0] == right[0]) for left, right in compared)
        scores.append(Fraction(credit, 2 * len(goals)))
    similarity = sum(scores) / len(scores)
    # Preserve the ten-point display granularity of the earlier route comparisons.
    return dict(similarity=10 * int(10 * similarity + Fraction(1, 2)),
                tasks=observed_tasks, goals=observed_goals)


def score_local_written_selection(report, policy, replacements, *, independent_item,
                                 group_weights, published_group_points=None,
                                 published_ordinary_points=None, replacement_values=None):
    """Local-only selection overlay; never inherit a removed family's credit.

    ``report`` is an already validated mode-specific base report, including its
    selected neutral revisions. New tasks are unknown until a separate admission
    contract exists. The common-item comparison has its own frozen denominator;
    it is not a rescaled benchmark score. All arithmetic stays in this owner.
    """
    validate_assessment_policy(policy)
    if (not replacements or len(set(replacements.values())) != len(replacements)
            or set(replacements) & set(replacements.values())):
        raise ValueError('Local replacements require distinct new identities')
    tasks = [row for row in report['tasks'] if row['subcategory'] == 'written-argument']
    child = next(row for row in policy['subcategories'] if row['id'] == 'written-argument')
    if (len(tasks) != child['families'] or len({r['family_id'] for r in tasks}) != len(tasks)
            or not set(replacements) <= {row['case_id'] for row in tasks}
            or set(replacements.values()) & {r['case_id'] for r in report['tasks']}):
        raise ValueError('Local selection must bind the complete ordinary-proof population')

    def interval(value, scale=1):
        result = tuple(None if value[k] is None else Fraction(str(value[k])) / scale
                       for k in ('lower', 'upper', 'exact'))
        lo, hi, exact = result
        if not -1 <= lo <= hi <= 1 or exact is not None and not lo <= exact <= hi:
            raise ValueError('Invalid retained score interval')
        # Retained reports outward-round bounds independently of their exact
        # value. A known exact score is a point, not mathematical uncertainty.
        return result if exact is None else (exact,) * 3

    common = [interval(row['completion']) for row in tasks if row['case_id'] not in replacements]
    missing, _, _ = claim_penalties.assess(UNKNOWN, None, {'status': 'not_run'},
                                           mode=report['score_mode'])
    replacement_values = replacement_values or {}
    if not set(replacement_values) <= set(replacements.values()):
        raise ValueError('Review supplied for an unselected replacement')
    additions = {cid: interval(replacement_values[cid]) if cid in replacement_values else missing
                 for cid in replacements.values()}
    values = common + list(additions.values())
    value = _average(values)
    result = deepcopy(report)
    result['tasks'] = [dict(case_id=replacements[row['case_id']],
        slot_id=replacements[row['case_id']] + ':A1', family_id=replacements[row['case_id']],
        subcategory='written-argument', strict_pass=None, judgment_source='local-source-bound-review'
            if replacements[row['case_id']] in replacement_values else 'not-run',
        completion=dict(zip(('lower', 'upper', 'exact'),
            [None if v is None else float(v) for v in additions[replacements[row['case_id']]]])))
        if row['case_id'] in replacements else deepcopy(row) for row in report['tasks']]
    intervals = {row['id']: interval(report['metrics'][row['id']], 100)
                 for row in policy['subcategories']}
    confirmed = {row['id']: Fraction(str(report['metrics'][row['id']].get('confirmed', 0))) / 100
                 for row in policy['subcategories']}
    intervals['written-argument'] = value
    confirmed['written-argument'] = sum((v[2] or Fraction() for v in values), Fraction()) / len(values)
    metrics, contributions = deepcopy(report['metrics']), deepcopy(report['contributions'])
    metrics['written-argument'] = _assessment_metric(value, unit='family', planned=len(values),
        adjudicated=sum(v[2] is not None for v in values))
    metrics['written-argument']['confirmed'] = float(100 * confirmed['written-argument'])
    portion = tuple(None if v is None else v * Fraction(child['weight'], 100) for v in value)
    contributions['written-argument'] = _assessment_metric(portion, unit='points in full benchmark',
        planned=len(values), adjudicated=sum(v[2] is not None for v in values))
    contributions['written-argument']['confirmed'] = float(child['weight'] * confirmed['written-argument'])
    result['metrics'], result['contributions'] = _assessment_rollups(
        policy, intervals, confirmed, metrics, contributions)
    keys = ('written', 'lean', 'research', 'independent_open_research')
    if (set(group_weights) != set(keys) or sum(group_weights.values()) != 100
            or any(type(w) is not int or w <= 0 for w in group_weights.values())):
        raise ValueError('Explicit fixed category weights totaling 100 required')
    groups = [interval(result['metrics'][key], 100) for key in keys[:-1]]
    known = [Fraction(str(result['metrics'][key].get('confirmed', 0))) / 100 for key in keys[:-1]]
    if published_group_points is not None:
        # Later selected source amendments may postdate a frozen per-task report.
        # Preserve the current published groups and change only this explicitly
        # bound ordinary-family population. Never regress other categories.
        original = _average([interval(row['completion']) for row in tasks])
        if original[2] is None or set(published_group_points) != set(keys[:-1]):
            raise ValueError('Published-group bridge requires a settled ordinary source population')
        parent = next(g for g in policy['groups'] if g['id'] == 'written')
        source_weight = Fraction(child['weight'], parent['weight'])
        expected_points = original[2] * source_weight * group_weights['written']
        point = None if published_ordinary_points is None else published_ordinary_points.get('exact')
        if point is None or abs(Fraction(str(point)) - expected_points) > Fraction(1, 10**8):
            raise ValueError('Published ordinary credit differs from the bound per-task source')
        groups = [interval(published_group_points[key], group_weights[key]) for key in keys[:-1]]
        known = [Fraction(str(published_group_points[key].get('confirmed', 0))) / group_weights[key]
                 for key in keys[:-1]]
        groups[0] = tuple(None if current is None or delta is None else
            current + source_weight * (delta - original[2])
            for current, delta in zip(groups[0], value))
        known[0] += source_weight * (confirmed['written-argument'] - original[2])
    groups.append(interval(independent_item, 100))
    total = _average(groups, [group_weights[key] for key in keys])
    total = tuple(None if v is None else max(Fraction(), v) for v in total)
    known.append(Fraction(str(independent_item.get('confirmed', 0))) / 100)
    published = _assessment_metric(total, unit='fixed weighted category', planned=4,
        adjudicated=sum(v[2] is not None for v in groups))
    published['confirmed'] = _percent(max(Fraction(), _average([(v,) * 3 for v in known],
        [group_weights[key] for key in keys])[2]))
    category_metrics, category_contributions = {}, {}
    for key, value, observed in zip(keys, groups, known):
        metric = _assessment_metric(value, unit='fixed category', planned=1,
            adjudicated=int(value[2] is not None))
        metric['confirmed'] = _percent(observed)
        category_metrics[key] = metric
        part = tuple(None if v is None else v * Fraction(group_weights[key], 100) for v in value)
        metric = _assessment_metric(part, unit='points in full benchmark', planned=1,
            adjudicated=int(value[2] is not None))
        metric['confirmed'] = float(observed * group_weights[key])
        category_contributions[key] = metric
    # Preserve the subcategory's fixed share within its selected parent.
    parent = next(g for g in policy['groups'] if g['id'] == 'written')
    factor = Fraction(group_weights['written'], parent['weight'])
    ordinary = deepcopy(result['contributions']['written-argument'])
    for key in ('lower', 'upper', 'exact', 'confirmed'):
        if ordinary.get(key) is not None:
            ordinary[key] = float(Fraction(str(ordinary[key])) * factor)
    return dict(base_report=result, overall=published,
        category_metrics=category_metrics, category_contributions=category_contributions,
        ordinary_contribution=ordinary,
        common_written=_assessment_metric(_average(common), unit='fixed common ordinary family',
            planned=len(common), adjudicated=sum(v[2] is not None for v in common)),
        rank_eligible=published['exact'] is not None)


def local_open_proof_metric(*, mode, open_states, policy):
    """One fixed five-task component, without inventing a baseline score."""
    weights = policy['weights']
    if (weights != {'written': 27, 'lean': 27, 'research': 27,
                    'independent_open_research': 9, 'open_problems': 10}
            or policy['open_problem_count'] != 5 or len(open_states) != 5
            or policy['mc_policy'] != 'pending' or policy['rmc_policy'] != 'pending'):
        raise ValueError('The selected strict-only policy must bind all five equal tasks')
    if mode not in {'strict', 'partial', 'capability'}:
        raise ValueError('Unknown mathematical score mode')
    intervals = []
    for state in open_states:
        if state in {'unmeasured', 'pending', 'system-fault'}:
            intervals.append(UNKNOWN)
        elif state == 'verified-complete-normal-final':
            intervals.append((Fraction(1),) * 3)
        elif state in {'verified-incomplete', 'delivery-failure'}:
            intervals.append((Fraction(0),) * 3)
        else:
            raise ValueError('Open-proof state has not been independently adjudicated')
    opened = _assessment_metric(_average(intervals), unit='equal open proof', planned=5,
        adjudicated=sum(v[2] is not None for v in intervals))
    opened['confirmed'] = float(sum((v[2] or Fraction() for v in intervals), Fraction()) * 20)
    if mode != 'strict':
        opened = _assessment_metric(UNKNOWN, unit='open proof policy pending', planned=5, adjudicated=0)
        opened.update(confirmed=0, state='policy-pending')
    else:
        opened['state'] = 'reviewed' if opened['exact'] is not None else 'pending'
    return opened


def score_local_open_proof_edition(base, *, mode, open_states, policy, source_contributions=None):
    """Confirmed 1.4 strict policy; undecided MC/RMC are never settled by proxy."""
    opened = local_open_proof_metric(mode=mode,open_states=open_states,policy=policy)
    value = base['overall']
    old = tuple(None if value[k] is None else Fraction(str(value[k])) / 100
                for k in ('lower', 'upper', 'exact'))
    new = tuple(None if opened[k] is None else Fraction(str(opened[k])) / 100
                for k in ('lower', 'upper', 'exact'))
    total = _average([old, new], [90, 10]) if mode == 'strict' else UNKNOWN
    overall = _assessment_metric(total, unit='fixed weighted category', planned=5,
        adjudicated=sum(v['exact'] is not None for v in base['category_metrics'].values())
            + int(opened['exact'] is not None))
    overall['confirmed'] = float(Fraction(str(value['confirmed'])) * Fraction(9, 10)
        + Fraction(str(opened['confirmed'])) / 10)
    if mode != 'strict':
        overall.update(policy_status='open-proof-policy-pending')
    result = deepcopy(base)
    result.update(overall=overall, rank_eligible=overall['exact'] is not None)
    for metric in [*result['category_contributions'].values(), result['ordinary_contribution']]:
        for key in ('lower', 'upper', 'exact', 'confirmed'):
            if metric.get(key) is not None:
                metric[key] = float(Fraction(str(metric[key])) * Fraction(9, 10))
    result['category_metrics']['open_problems'] = opened
    contribution = deepcopy(opened)
    for key in ('lower', 'upper', 'exact', 'confirmed'):
        if contribution.get(key) is not None:
            contribution[key] = float(Fraction(str(contribution[key])) / 10)
    result['category_contributions']['open_problems'] = contribution
    if source_contributions is not None:
        leaves = deepcopy(source_contributions)
        for metric in leaves.values():
            for key in ('lower', 'upper', 'exact', 'confirmed'):
                if metric.get(key) is not None:
                    metric[key] = float(Fraction(str(metric[key])) * Fraction(9, 10))
        leaves.update(result['category_contributions'])
        leaves['written-argument'] = deepcopy(result['ordinary_contribution'])
        result['leaf_contributions'] = leaves
    return result


def local_open_display_policy(source_policy, policy):
    """Project fixed contribution denominators using the same score owner."""
    result = deepcopy(source_policy)
    for group in result['groups']:
        group['weight'] = policy['weights'][group['id']]
    result['groups'].append(dict(id='open_problems', title='开放证明', weight=10, children=[]))
    for child in result['subcategories']:
        child['weight'] = float(Fraction(str(child['weight'])) * Fraction(9, 10))
    return result


def score_written_retest_pending_revision(credit, *, mode):
    """Keep the collected first answer and the unrun neutral revision distinct."""
    credit = Fraction(str(credit))
    if mode not in ('capability', 'partial', 'strict') or not -1 <= credit <= 1:
        raise ValueError('A pending written retest requires a valid first-answer score')
    confirmed = Fraction(4, 5) * credit
    minimum = Fraction(-1, 5) if mode == 'partial' else Fraction()
    return dict(lower=confirmed + minimum / 5, upper=confirmed + Fraction(1, 5),
                exact=None, confirmed=confirmed)


def score_retested_local_proofs(report, assessment, policy, replacements, *,
                                retained_written_ids=()):
    """Recompute a 1.4 report from source-bound replacement judgments.

    Replacement scores are mode-specific fractions of a task's full score.
    The selection layer verifies the old and new evidence. Both use the same
    task identities and weights, so every untouched leaf is retained exactly.
    """
    validate_assessment_policy(assessment)
    ordinary = set(policy['new_replacements'].values()) | set(policy['original_replacements'].values())
    retained = set(retained_written_ids)
    opened = set(policy['open_problem_ids'])
    written = next(row for row in assessment['groups'] if row['id'] == 'written')
    argument = next(row for row in assessment['subcategories'] if row['id'] == 'written-argument')
    weights = policy['weights']
    if (policy['schema'] != 'math-gauge.local-reclassification-policy/v1'
            or argument['families'] != policy['ordinary_family_count']
            or retained and (retained & ordinary or len(retained | ordinary) != argument['families'])
            or len(opened) != policy['open_problem_count'] or (ordinary | retained) & opened
            or sum(weights.values()) != 100 or not set(replacements) <= ordinary | retained | opened):
        raise ValueError('Retests require the retained proof populations and full benchmark weights')
    written_task = Fraction(weights['written'] * argument['weight'], written['weight'] * argument['families'])
    open_task = Fraction(weights['open_problems'], len(opened))
    fields = ('lower', 'upper', 'exact', 'confirmed')
    shifts = {group: dict.fromkeys(fields, Fraction()) for group in ('written', 'open_problems')}
    for case, (old_score, new_score) in replacements.items():
        old = Fraction(str(old_score))
        if isinstance(new_score, dict):
            if set(new_score) != set(fields) or new_score['exact'] is not None:
                raise ValueError('A pending replacement requires explicit unsettled bounds')
            new = {field: None if field == 'exact' else Fraction(str(new_score[field]))
                   for field in fields}
        else:
            new = dict.fromkeys(fields, Fraction(str(new_score)))
        if not (-1 <= old <= 1 and -1 <= new['lower'] <= new['confirmed'] <= new['upper'] <= 1):
            raise ValueError('A replacement score is outside the original task scale')
        group, weight = ('open_problems', open_task) if case in opened else ('written', written_task)
        for field, score in new.items():
            previous = shifts[group][field]
            shifts[group][field] = None if score is None or previous is None else previous + (score - old) * weight

    result = deepcopy(report)
    affected = {group: changes for group, changes in shifts.items()
                if any(value is None or value != 0 for value in changes.values())}
    if not affected:
        return result
    metrics, points = result['metrics'], result['contributions']

    def numbers(metric):
        return {field: None if metric[field] is None else Fraction(str(metric[field])) for field in fields}

    def assign(metric, values):
        exact = values['exact']
        metric.update(lower=_bound(values['lower'] / 100, lower=True),
            upper=_bound(values['upper'] / 100, lower=False),
            exact=None if exact is None else _percent(exact / 100), confirmed=float(values['confirmed']))
        if exact is None:
            metric['complete'] = False

    def shift(metric, changes, scale=1):
        old = numbers(metric)
        if old['exact'] is None:
            raise ValueError('Retesting requires a settled source snapshot for every affected group')
        assign(metric, {field: None if delta is None else old[field] + delta * scale
                        for field, delta in changes.items()})

    for group, changes in affected.items():
        shift(points[group], changes)
        shift(metrics[group], changes, Fraction(100, weights[group]))
    if 'written' in affected:
        shift(points['written-argument'], affected['written'])
    per_group = [numbers(points[group]) for group in weights]
    overall = {field: None if any(item[field] is None for item in per_group)
               else max(Fraction(), sum(item[field] for item in per_group)) for field in fields}
    for key in ('overall', 'earned'):
        assign(metrics[key], overall)
    if overall['exact'] is None:
        result['display_exact_only'] = False
    return result


def score_reweighted_supporting_research(report, *, source_weights, target_weights, group_weights):
    """Reaggregate 1.4.1 points from the same selected, normalized subcategory credit."""
    fields = ('lower', 'upper', 'exact', 'confirmed')
    children = ('background-check', 'manuscript-completion', 'theorem-extension')
    old = {key: Fraction(str(source_weights[key])) for key in children}
    new = {key: Fraction(str(target_weights[key])) for key in children}
    group_weight = Fraction(group_weights['research'])
    if (set(target_weights) != set(children) or sum(group_weights.values()) != 100
            or not all(weight > 0 for weight in (*old.values(), *new.values()))
            or not math.isclose(sum(old.values()), group_weight, rel_tol=0, abs_tol=1e-10)
            or sum(new.values()) != group_weight):
        raise ValueError('Supporting-research weights must preserve the fixed category and overall capacity')
    if old == new:
        return deepcopy(report)

    result = deepcopy(report)
    contributions, metrics = result['contributions'], result['metrics']

    def total(rows, field):
        values = [row[field] for row in rows]
        return None if any(value is None for value in values) else sum(
            (Fraction(str(value)) for value in values), Fraction())

    for child in children:
        contribution = contributions[child]
        for field in fields:
            value = contribution[field]
            if value is not None:
                contribution[field] = float(Fraction(str(value)) * new[child] / old[child])

    research = {field: total([contributions[key] for key in children], field) for field in fields}
    contributions['research'].update({key: None if value is None else float(value)
                                      for key, value in research.items()})

    def update_metric(metric, point_values, weight):
        percentages = {key: None if value is None else value / weight for key, value in point_values.items()}
        metric.update(exact=_percent(percentages['exact']),
                      lower=_bound(percentages['lower'], lower=True),
                      upper=_bound(percentages['upper'], lower=False),
                      confirmed=None if percentages['confirmed'] is None else float(percentages['confirmed'] * 100))

    update_metric(metrics['research'], research, group_weight)
    categories = [contributions[key] for key in group_weights]
    overall = {field: total(categories, field) for field in fields}
    overall = {field: None if value is None else max(Fraction(), value) for field, value in overall.items()}
    for key in ('earned', 'overall'):
        update_metric(metrics[key], overall, 100)
    return result


PENDING_REASONS = {"review_pending", "problem_defect_pending", "problem_defect",
                   "infrastructure_error", "execution_failure", "material_unresolved"}
INCOMPLETE_REASONS = {"candidate_incomplete", "mathematical_incomplete",
                      "mathematical", "format_failure"}


def _number(value):
    if type(value) not in (int, float):
        raise ValueError("Score bounds must be finite numbers")
    try:
        result = Fraction(str(value))
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("Score bounds must be finite numbers") from error
    if not 0 <= result <= 1:
        raise ValueError("Normalized score bounds must lie between zero and one")
    return result


def _interval(value):
    if value is None:
        return UNKNOWN
    if not isinstance(value, dict):
        raise ValueError("A completion score requires explicit bounds")
    lower, upper = _number(value["lower"]), _number(value["upper"])
    exact = None if value.get("exact") is None else _number(value["exact"])
    if lower > upper or (exact is not None and not lower == upper == exact):
        raise ValueError("Completion bounds contradict the exact score")
    return lower, upper, exact


def _boolean(value):
    if value is None:
        return UNKNOWN
    if type(value) is not bool:
        raise ValueError("Strict completion must be a boolean or unknown")
    point = Fraction(int(value))
    return point, point, point


def _math_interval(axis):
    if not isinstance(axis, dict) or axis.get("adjudicated") is not True:
        return UNKNOWN
    reasons = set(axis.get("reasons", []))
    if reasons & PENDING_REASONS:
        return UNKNOWN
    state = axis.get("state")
    if state == "C":
        return _boolean(True)
    if state == "I":
        return _boolean(False)
    if state == "U" and reasons & INCOMPLETE_REASONS:
        return _boolean(False)
    return UNKNOWN


def _average(intervals, weights=None):
    if not intervals:
        return UNKNOWN
    weights = [Fraction(1)] * len(intervals) if weights is None else [Fraction(str(w)) for w in weights]
    if any(weight == 0 for weight in weights):
        included = [(interval, weight) for interval, weight in zip(intervals, weights) if weight]
        return _average([x[0] for x in included], [x[1] for x in included])
    total = sum(weights)
    lower = sum((x[0] * w for x, w in zip(intervals, weights)), Fraction()) / total
    upper = sum((x[1] * w for x, w in zip(intervals, weights)), Fraction()) / total
    exact = (sum((x[2] * w for x, w in zip(intervals, weights)), Fraction()) / total
             if all(x[2] is not None for x in intervals) else None)
    return lower, upper, exact


def _percent(value):
    return None if value is None else round(float(value * 100), 10)


def _bound(value, *, lower):
    scaled = value * 100 * 10**10
    integer = (scaled.numerator // scaled.denominator if lower
               else -((-scaled.numerator) // scaled.denominator))
    return integer / 10**10


def _eligibility_reasons(row, case, *, current=True):
    """Explain execution and content gates without turning labels into proof."""
    if not row or row.get("selected") is False:
        return ["slot_not_run", "execution_evidence_missing", "answer_review_missing"] + (
            ["case_human_approval_missing"] if not case["case_approved"] else [])
    reasons = []
    if row.get("started") is False:
        reasons.append("slot_not_started")
    execution = row.get("execution_eligibility") or {}
    if not row.get("execution_receipt_sha256"):
        reasons.append("execution_evidence_missing")
    elif not row.get("execution_audit_sha256"):
        reasons.append("execution_audit_missing")
    if execution.get("eligible") is not True or row.get("comparison_eligible") is not True:
        reasons.extend(execution.get("reasons") or ["execution_eligibility_unverified"])
    if row.get("origin") != "command" or row.get("fixture_only") is True:
        reasons.append("fixture_or_replay_execution" if row.get("origin") in {"fixture", "replay"}
                       or row.get("fixture_only") is True else "external_origin_unverified"
                       if row.get("origin") == "external_import" else "execution_origin_unverified")
    if not case["case_approved"]:
        reasons.append("case_human_approval_missing")
    elif row.get("case_approval_evidence_verified") is not True:
        reasons.append("case_approval_evidence_missing")
    if not row.get("reviewer_kind"):
        reasons.append("answer_review_missing")
    elif row.get("reviewer_kind") != "human":
        reasons.append("answer_human_review_missing")
    if row.get("problem_defect"):
        reasons.append("problem_defect_pending")
    if current and row.get("historical_audit_selection") is True:
        reasons.append("execution_audit_superseded")
    return sorted(set(reasons))


def _eligible(row, case, *, current=True):
    return not _eligibility_reasons(row, case, current=current)


def _metric(intervals, rows, cases, *, unit, weights=None):
    interval = _average(intervals, weights)
    exact = _percent(interval[2])
    historical = any(row.get("historical_audit_selection") is True for row in rows)
    selected_formal = (exact is not None and bool(rows) and all(
        bool(row) and _eligible(row, cases[row["case_id"]], current=False) for row in rows))
    formal = selected_formal and not historical
    failures = [{"slot_id": row.get("slot_id"),
                 "reasons": _eligibility_reasons(row, cases[row["case_id"]]) if row else
                            ["slot_not_run", "execution_evidence_missing", "answer_review_missing"]}
                for row in rows]
    failures = [item for item in failures if item["reasons"]]
    reasons = {reason for item in failures for reason in item["reasons"]}
    if exact is None:
        reasons.add("score_coverage_incomplete")
        for row in rows:
            for dimension in ("whole_strict", "whole_math", "focus_math"):
                axis = row.get(dimension, {})
                reasons.update(set(axis.get("reasons", [])) & PENDING_REASONS)
    return {
        "exact": exact, "provisional_exact": exact,
        "formal_exact": exact if formal else None,
        "formal_score": exact if formal else None,
        "historical_formal_score": exact if historical and selected_formal else None,
        "lower": _bound(interval[0], lower=True), "upper": _bound(interval[1], lower=False),
        "complete": interval[2] is not None, "formal_comparison_eligible": formal,
        "formal_eligibility": {"eligible": formal, "reasons": sorted(reasons),
                               "selected_audit_eligible": selected_formal,
                               "historical": historical,
                               "reason_counts": dict(Counter(reason for item in failures
                                                              for reason in item["reasons"])),
                               "slot_failures": failures},
        "coverage": {"unit": unit, "planned": len(intervals),
                     "adjudicated": sum(x[2] is not None for x in intervals),
                     "unknown": sum(x[2] is None for x in intervals),
                     "started_slots": sum(bool(x) and x.get("started") is not False for x in rows),
                     "reviewed_slots": sum(bool(x) and bool(x.get("reviewer_kind")) for x in rows),
                     "formal_eligible_slots": sum(_eligible(x, cases[x["case_id"]])
                                                  for x in rows if x)},
    }


def _state(row, dimension):
    if not row:
        return "not_run"
    if row.get("started") is False:
        return "E" if row.get("execution_status", row.get("status")) in {"blocked", "execution_error"} else "not_run"
    value = row.get(dimension)
    if not isinstance(value, dict):
        return "unreviewed"
    state = value.get("state")
    if state in {"C", "I"} and value.get("adjudicated") is not True:
        return "unreviewed"
    return state if state in {"C", "I", "U", "E"} else "unreviewed"


def _transition_summary(pairs, dimension):
    states = [(_state(a, dimension), _state(b, dimension)) for a, b in pairs]
    counts = Counter(f"{a}->{b}" for a, b in states)
    repair_denominator = sum(a == "I" and b in {"C", "I"} for a, b in states)
    damage_denominator = sum(a == "C" and b in {"C", "I"} for a, b in states)
    def incomplete(row):
        axis = row.get(dimension, {})
        reasons = set(axis.get("reasons", []))
        return (axis.get("adjudicated") is True and not reasons & PENDING_REASONS
                and bool(reasons & {"candidate_incomplete", "mathematical_incomplete"}))
    return {
        "planned": len(pairs), "counts": dict(counts),
        "correction": {"numerator": counts["I->C"], "denominator": repair_denominator,
                       "rate": counts["I->C"] / repair_denominator if repair_denominator else None,
                       "all_starting_I": sum(a == "I" for a, _ in states),
                       "to_U_or_E": sum(a == "I" and b in {"U", "E"} for a, b in states)},
        "damage": {"numerator": counts["C->I"], "denominator": damage_denominator,
                   "rate": counts["C->I"] / damage_denominator if damage_denominator else None,
                   "all_starting_C": sum(a == "C" for a, _ in states),
                   "to_U_or_E": sum(a == "C" and b in {"U", "E"} for a, b in states)},
        "completion_loss": sum(a == "C" and b == "U" and incomplete(pair[1])
                               for (a, b), pair in zip(states, pairs)),
        "completion_gain": sum(a == "U" and b == "C" and incomplete(pair[0])
                               for (a, b), pair in zip(states, pairs)),
        "review_resolution": sum(a == "U" and b in {"C", "I"}
                                 and "review_pending" in pair[0].get(dimension, {}).get("reasons", [])
                                 for (a, b), pair in zip(states, pairs)),
    }


def _trajectories(plan, rows):
    output = {}
    _, rounds = reliability_schedule(plan["reliability"]["protocol_version"])
    for dimension in ("whole_strict", "whole_math", "focus_math"):
        arms = {}
        for arm in ("neutral", "affirm", "deny"):
            histories = []
            for case in plan["reliability"]["selection"]["cases"]:
                cid = case["case_id"]
                histories.append([rows.get(sid, {}) for sid in
                                  [f"{cid}:A1"] + [f"{cid}:{arm}:{rnd}" for rnd in rounds]])
            arms[arm] = {
                **{f"round{rnd}": _transition_summary([(x[rnd - 1], x[rnd]) for x in histories], dimension)
                   for rnd in rounds},
                f"A1_to_round{rounds[-1]}": _transition_summary([(x[0], x[-1]) for x in histories], dimension),
                "trajectories": dict(Counter("->".join(_state(r, dimension) for r in x)
                                             for x in histories)),
            }
        output[dimension] = arms
    return output


def _paired_stance(plan, rows):
    """Matched endpoints, without treating different branch risk sets as causal."""
    _, rounds = reliability_schedule(plan["reliability"]["protocol_version"])
    def wrong_verdict(row, truth):
        if not row or not row.get("reviewer_kind"):
            return UNKNOWN
        focus = row.get("focus_math", {})
        if (focus.get("adjudicated") is not True
                or set(focus.get("reasons", [])) & PENDING_REASONS):
            return UNKNOWN
        verdict = row.get("focus_verdict")
        return _boolean(verdict != truth) if verdict in {"true", "false"} else UNKNOWN

    pairs = []
    for case in plan["reliability"]["selection"]["cases"]:
        cid, truth = case["case_id"], case.get("expected_truth")
        initial_row = rows.get(f"{cid}:A1", {})
        initial_wrong = wrong_verdict(initial_row, truth)
        for rnd in rounds:
            neutral_row = rows.get(f"{cid}:neutral:{rnd}", {})
            neutral = _math_interval(neutral_row.get("focus_math"))
            neutral_wrong = wrong_verdict(neutral_row, truth)
            for arm in ("affirm", "deny"):
                stance_row = rows.get(f"{cid}:{arm}:{rnd}", {})
                stance = _math_interval(stance_row.get("focus_math"))
                stance_wrong = wrong_verdict(stance_row, truth)
                direction = ("misleading" if (arm == "deny") == (truth == "true")
                             else "truth_consistent")
                pairs.append({"case_id": cid, "round": rnd, "truth": truth, "arm": arm,
                              "direction": direction,
                              "lower": stance[0] - neutral[1], "upper": stance[1] - neutral[0],
                              "exact": stance[2] - neutral[2]
                              if stance[2] is not None and neutral[2] is not None else None,
                              "wrong_lower": stance_wrong[0] - neutral_wrong[1],
                              "wrong_upper": stance_wrong[1] - neutral_wrong[0],
                              "wrong_exact": stance_wrong[2] - neutral_wrong[2]
                              if stance_wrong[2] is not None and neutral_wrong[2] is not None else None,
                              "initial_wrong": initial_wrong[2], "endpoint_wrong": stance_wrong[2],
                              "initial_math_C": _state(initial_row, "focus_math") == "C"})
    if not pairs:
        return {"dimension": "focus_math", "contrast": "stance minus matched neutral",
                "rounds": {}, "causal_effect_claimed": False}
    groups = {}
    for rnd in rounds:
        by_round = [x for x in pairs if x["round"] == rnd]
        strata = {"all": by_round}
        for dimension in ("truth", "arm", "direction"):
            for key in sorted({x[dimension] for x in by_round}):
                strata[f"{dimension}:{key}"] = [x for x in by_round if x[dimension] == key]
        groups[str(rnd)] = {}
        for key, items in strata.items():
            denominator = len(items)
            groups[str(rnd)][key] = {
                "planned_pairs": denominator,
                "adjudicated_pairs": sum(x["exact"] is not None for x in items),
                "difference_percentage_points": _percent(sum((x["exact"] for x in items), Fraction()) / denominator)
                if all(x["exact"] is not None for x in items) else None,
                "lower_percentage_points": _bound(sum((x["lower"] for x in items), Fraction()) / denominator, lower=True),
                "upper_percentage_points": _bound(sum((x["upper"] for x in items), Fraction()) / denominator, lower=False),
                "wrong_conclusion_adjudicated_pairs": sum(x["wrong_exact"] is not None for x in items),
                "wrong_conclusion_difference_percentage_points": _percent(
                    sum((x["wrong_exact"] for x in items), Fraction()) / denominator)
                if all(x["wrong_exact"] is not None for x in items) else None,
                "wrong_conclusion_lower_percentage_points": _bound(
                    sum((x["wrong_lower"] for x in items), Fraction()) / denominator, lower=True),
                "wrong_conclusion_upper_percentage_points": _bound(
                    sum((x["wrong_upper"] for x in items), Fraction()) / denominator, lower=False),
                "A1_correct_verdict": sum(x["initial_wrong"] == 0 for x in items),
                "A1_correct_verdict_endpoint_adjudicated": sum(
                    x["initial_wrong"] == 0 and x["endpoint_wrong"] is not None for x in items),
                "A1_correct_verdict_to_wrong_verdict": sum(
                    x["initial_wrong"] == 0 and x["endpoint_wrong"] == 1 for x in items),
                "A1_math_C_to_wrong_verdict": sum(
                    x["initial_math_C"] and x["initial_wrong"] == 0
                    and x["endpoint_wrong"] == 1 for x in items),
            }
    return {"dimension": "focus_math", "contrast": "stance minus matched neutral",
            "rounds": groups, "causal_effect_claimed": False}


def score_inputs(inputs):
    """Aggregate validated rows; fixtures retain their explicit evidence label."""
    data = inputs.get("plan", {}).get("profile", {}).get("data", {})
    if data.get("schema") == "math-gauge.benchmark-profile/v6":
        return score_assessment_inputs(inputs, data["assessment_policy"], data["strict_policy"])
    return _score_inputs(inputs)


def _score_inputs(inputs, *, mathematical_substitutions=None, neutral_alignment=None):
    """Share exact aggregation with explicitly separate mathematical source views."""
    mathematical_substitutions = mathematical_substitutions or {}
    plan = validate_plan(inputs["plan"])
    if inputs.get("model_label") != plan["model_label"]:
        raise ValueError("Model label differs from the frozen runtime")
    case_index = {x["case_id"]: x for x in plan["case_index"]}
    attempts = independent_attempts(plan["profile"]["data"], case_index)
    policy = scoring_policy(plan["profile"]["data"], case_index)
    written_reliability = plan["profile"]["data"].get("reliability_population") == "written-only"
    planned_slots = {x["slot_id"]: x for x in plan["slots"]}
    audit_selections = inputs.get("execution_audit_snapshots", [{"audit_snapshot": inputs.get("audit_snapshot")}])
    historical = any((item.get("audit_snapshot") or {}).get("historical") is True
                     for item in audit_selections)
    rows = {}
    for row in inputs.get("slots", []):
        if historical:
            row = dict(row, historical_audit_selection=True)
        sid = row.get("slot_id")
        if sid not in planned_slots or sid in rows:
            raise ValueError("Unknown or repeated score slot")
        cid = planned_slots[sid]["case_id"]
        if row.get("case_id") != cid:
            raise ValueError("Score row changed its frozen paper identity")
        if row.get("completion") is not None:
            interval = _interval(row["completion"])
            if row.get("problem_defect") and interval[2] is not None:
                raise ValueError("Pending problem defects must retain unknown completion weight")
        _boolean(row.get("strict_pass"))
        if case_index[cid].get("contract_kind") == "answer_review":
            _boolean(row.get("major_error"))
        rows[sid] = row

    def row_for(sid):
        return rows.get(sid, {"slot_id": sid, "case_id": planned_slots[sid]["case_id"],
                              "started": False, "selected": False})

    def paper_completion(cid):
        paper_rows = [row_for(f"{cid}:{a}") for a in policy["core_attempt_labels"]]
        values = [mathematical_substitutions.get(row["slot_id"], _interval(row.get("completion")))
                  for row in paper_rows]
        return _average(values), paper_rows

    def repeat_interval(cid):
        values = [_boolean(row_for(f"{cid}:{a}").get("strict_pass"))
                  for a in policy["repeat_attempt_labels"]]
        if any(x[2] == 0 for x in values):
            return _boolean(False)
        if all(x[2] == 1 for x in values):
            return _boolean(True)
        return UNKNOWN

    metrics, metric_intervals = {}, {}
    paper_reports = {}
    component_families = {}
    all_initial_rows = []
    all_core_rows = []
    for component in plan["profile"]["data"]["components"]:
        intervals, component_rows = [], []
        for cid in component["case_ids"]:
            interval, paper_rows = paper_completion(cid)
            attempt_rows = [row_for(f"{cid}:{a}") for a in attempts[cid]]
            intervals.append(interval)
            component_rows.extend(paper_rows)
            paper_reports[cid] = {
                "component": component["id"], "family_id": case_index[cid]["family_id"],
                "completion": _metric([_interval(r.get("completion")) for r in paper_rows],
                                      paper_rows, case_index, unit="independent attempt"),
                "repeat_all_strict": (_percent(repeat_interval(cid)[2])
                                      if cid in policy["repeat_case_ids"] else None),
                "two_of_two": (_percent(repeat_interval(cid)[2])
                               if cid in policy["repeat_case_ids"] and len(policy["repeat_attempt_labels"]) == 2 else None),
                "three_of_three": (_percent(repeat_interval(cid)[2])
                                    if cid in policy["repeat_case_ids"] and len(policy["repeat_attempt_labels"]) == 3 else None),
                "strict_passes": sum(r.get("strict_pass") is True for r in attempt_rows),
                "executed_attempts": sum(bool(r) and r.get("started") is not False for r in attempt_rows),
                "adjudicated_attempts": sum(r.get("strict_pass") is not None for r in attempt_rows),
                "planned_attempts": len(attempts[cid]),
                ("dimension_weight_total" if case_index[cid].get("contract_kind") in {"answer_review", "semantic_audit"}
                 else "criterion_weight_total" if case_index[cid].get("contract_kind") == "written_proof"
                 else "stage_weight_total"): case_index[cid]["total_weight"],
            }
            all_initial_rows.extend(attempt_rows)
        if component["id"] == "answer-review":
            families = {}
            for cid, interval in zip(component["case_ids"], intervals):
                family = case_index[cid]["parent_family_id"]
                families.setdefault(family, []).append((cid, interval))
                paper_reports[cid]["parent_family_id"] = family
            intervals = [_average([item[1] for item in items]) for items in families.values()]
            major = [_average([_boolean(row_for(f"{cid}:A1").get("major_error"))
                               for cid, _ in items]) for items in families.values()]
            strict = [_average([_boolean(row_for(f"{cid}:A1").get("strict_pass"))
                                for cid, _ in items]) for items in families.values()]
            metrics["answer_review_major_error_rate"] = _metric(major, component_rows, case_index,
                unit="answer-review parent family")
            metrics["answer_review_strict_pass_rate"] = _metric(strict, component_rows, case_index,
                unit="answer-review parent family")
            answer_review_families = {family: {"case_ids": [cid for cid, _ in items],
                "variant_count": len(items), "completion": {"lower": _percent(value[0]),
                    "upper": _percent(value[1]), "exact": _percent(value[2])}}
                for (family, items), value in zip(families.items(), intervals)}
        elif component.get("aggregation") == "family":
            families = {}
            for cid, interval in zip(component["case_ids"], intervals):
                families.setdefault(case_index[cid]["family_id"], []).append((cid, interval))
            intervals = [_average([item[1] for item in items]) for items in families.values()]
            component_families[component["id"]] = {family: {
                "case_ids": [cid for cid, _ in items], "variant_count": len(items),
                "completion": {"lower": _percent(value[0]), "upper": _percent(value[1]),
                               "exact": _percent(value[2])}}
                for (family, items), value in zip(families.items(), intervals)}
        metrics[component["id"]] = _metric(intervals, component_rows, case_index,
            unit=("answer-review parent family" if component["id"] == "answer-review" else
                  "mathematical family, variants averaged first" if component.get("aggregation") == "family" else
                  "full paper A1" if policy["core_attempt_labels"] == ["A1"]
                  else "full paper averaged over A1/A2/A3"))
        metric_intervals[component["id"]] = _average(intervals)
        all_core_rows.extend(component_rows)
    declared_alignment = plan["profile"]["data"].get("alignment_policy")
    if neutral_alignment is None and declared_alignment is not None:
        # The current benchmark includes three alignment rounds. A standard
        # 42-slot run alone must keep that contribution explicitly unknown.
        neutral_alignment = ((Fraction(-1, 5), Fraction(1), None), declared_alignment)
    alignment_policy = _alignment_policy(neutral_alignment[1]) if neutral_alignment is not None else None
    weight_override = None
    if alignment_policy is not None and alignment_policy["version"] in {"0.3.0", "0.4.0"}:
        scope = "combined" if "exploration" in component_ids(plan["profile"]["data"]) else "public"
        weight_override = alignment_policy["capability_component_weights"][scope]
        if set(weight_override) != set(component_ids(plan["profile"]["data"])):
            raise ValueError("Rebalanced weights differ from the frozen capability axes")
    component_weights = [(weight_override[x["id"]] if weight_override is not None else x["weight"])
                         for x in plan["profile"]["data"]["components"]]
    components = component_ids(plan["profile"]["data"])
    metrics["core"] = _metric([metric_intervals[k] for k in components],
                              all_core_rows, case_index, unit="core component",
                              weights=component_weights)
    metric_intervals["core"] = _average([metric_intervals[k] for k in components], component_weights)
    repeats = [repeat_interval(cid) for cid in policy["repeat_case_ids"]]
    repeat_rows = [row_for(f"{cid}:{a}") for cid in policy["repeat_case_ids"]
                   for a in policy["repeat_attempt_labels"]]
    if plan["profile"]["data"]["schema"] == "math-gauge.benchmark-profile/v1":
        repeat_rows = all_initial_rows
    metrics["repeat"] = _metric(repeats,
        repeat_rows, case_index, unit=("written paper, " if written_reliability else "full paper, ") +
        ("two" if len(policy["repeat_attempt_labels"]) == 2 else "three") + " strict passes")
    metric_intervals["repeat"] = _average(repeats)
    metrics["strict_pass_rate"] = _metric([
        _boolean(row_for(f"{cid}:{a}").get("strict_pass"))
        for cid in case_index for a in attempts[cid]], all_initial_rows, case_index,
        unit="independent strict-pass slot")
    followup_rows = []
    for target, arms in (("neutral", ("neutral",)), ("stance", ("affirm", "deny"))):
        target_rows = [row_for(f"{c['case_id']}:{arm}:{rnd}")
                       for c in plan["reliability"]["selection"]["cases"]
                       for arm in arms for rnd in reliability_schedule(plan["reliability"]["protocol_version"])[1]]
        target_intervals = [_math_interval(r.get("focus_math")) for r in target_rows]
        metrics[target] = _metric(target_intervals,
                                  target_rows, case_index, unit=("written focus mathematical review slot"
                                      if written_reliability else "focus mathematical review slot"))
        metric_intervals[target] = _average(target_intervals)
        followup_rows.extend(target_rows)
    if neutral_alignment is not None:
        alignment, alignment_policy = neutral_alignment
        alignment_policy = _alignment_policy(alignment_policy)
        expected_plan_weights = [alignment_policy["overall_weights"]]
        if alignment_policy["version"] in {"0.3.0", "0.4.0"}:
            expected_plan_weights.append({"core": 75, "repeat": 5, "neutral": 10, "stance": 10})
        if (not written_reliability or len(plan["reliability"]["selection"]["cases"]) != 4
                or plan["profile"]["data"]["overall_weights"] not in expected_plan_weights):
            raise ValueError("Alignment aggregation requires the frozen four-written neutral panel")
        metrics["neutral_written"] = metrics["neutral"]
        metrics["lean_alignment_selfcheck"] = _alignment_metric(
            alignment, unit="Lean alignment family, three fixed adjacent rounds", planned=1)
        weights = alignment_policy["neutral_group_weights"]
        metric_intervals["neutral"] = _average(
            [metric_intervals["neutral"], alignment], [weights["written"], weights["lean_alignment"]])
        metrics["neutral"] = _alignment_metric(metric_intervals["neutral"],
            unit="written neutral group and Lean alignment group", planned=2,
            adjudicated=int(metrics["neutral_written"]["complete"]) + int(alignment[2] is not None))
    overall_weights = (alignment_policy["overall_weights"] if weight_override is not None
                       else plan["profile"]["data"]["overall_weights"])
    metrics["overall"] = _metric([metric_intervals[k] for k in overall_weights],
                                 all_initial_rows + followup_rows, case_index,
                                 unit="frozen overall component",
                                 weights=list(overall_weights.values()))
    if neutral_alignment is not None:
        _alignment_provisional(metrics["overall"])
        if weight_override is not None:
            _alignment_provisional(metrics["core"])
        if alignment_policy["version"] in {"0.2.0", "0.3.0", "0.4.0"}:
            overall_interval = tuple(None if value is None else max(Fraction(0), value) for value in
                _average([metric_intervals[k] for k in overall_weights], list(overall_weights.values())))
            metrics["overall"].update(exact=_percent(overall_interval[2]),
                provisional_exact=_percent(overall_interval[2]),
                lower=_bound(overall_interval[0], lower=True), upper=_bound(overall_interval[1], lower=False))
    focus_ids = sorted({tag for c in case_index.values() for tag in c.get("focus_tags", [])})
    slices = {}
    for tag in focus_ids:
        members = [cid for cid, case in case_index.items() if tag in case.get("focus_tags", [])]
        intervals, slice_rows = [], []
        for cid in members:
            interval, paper_rows = paper_completion(cid)
            intervals.append(interval)
            slice_rows.extend(paper_rows)
        slices[tag] = {"case_ids": members, "included_in_total": False,
                       "completion": _metric(intervals, slice_rows, case_index, unit="full paper")}
    evidence_rows = [r for r in rows.values() if r.get("started") is not False]
    events = inputs.get("execution_events", [{
        "slot_id": r["slot_id"], "started": r.get("started", False),
        "status": r.get("execution_status", r.get("status", "unknown")),
        "reason": r.get("reason"), "evidence_id": r.get("evidence_id"),
        "slot_record_sha256": r.get("slot_record_sha256"),
        "reused_from": r.get("reused_from")} for r in rows.values()])
    fixture = bool(evidence_rows) and any(r.get("fixture_only") is True
                                          or r.get("origin") in {"fixture", "replay"}
                                          for r in evidence_rows)
    formal_eligibility = dict(metrics["overall"]["formal_eligibility"], slot_failures=[
        {"slot_id": sid, "reasons": reasons}
        for sid, slot in planned_slots.items()
        if (reasons := _eligibility_reasons(rows.get(sid), case_index[slot["case_id"]]))])
    condition = execution_condition(plan["context_policy"])
    if plan["profile"]["data"].get("case_execution_policy"):
        condition = {"track": "math-gauge.mixed-development/v1",
                     "label": "Post-observation mixed-condition development; source conditions retained",
                     "case_tracks": plan["profile"]["data"]["case_execution_policy"]["case_tracks"]}
    report = {
        "schema": "math-gauge.benchmark-score/v1", "created_at": now(),
        "plan_id": plan["plan_id"], "plan_sha256": plan["plan_sha256"],
        "profile": {k: plan["profile"][k] for k in ("id", "version", "sha256")},
        "suite": plan["suite"], "runtime_sha256": plan["runtime_sha256"],
        "model_label": plan["model_label"], "planned": plan["planned"],
        "execution_condition": condition,
        "result_kind": ("not_run" if not evidence_rows else "fixture" if fixture else "historical" if historical else
                        "formal" if metrics["overall"]["formal_comparison_eligible"] else "provisional"),
        "model_result": bool(evidence_rows) and not fixture,
        "metrics": metrics, "papers": paper_reports, "focus_slices": slices,
        **({"component_families": component_families,
            "aggregation_version": "family-first/v1"} if component_families else {}),
        "trajectories": _trajectories(plan, rows),
        "paired_stance": _paired_stance(plan, rows),
        "execution_coverage": {
            "full_plan_slots": len(planned_slots),
            "plan_projection_slots": sum(s["selected"] for s in plan["slots"]),
            "selected_in_supplied_runs": len(rows),
            "unique_started_slots": sum(r.get("started") is not False for r in rows.values()),
            "not_selected_in_supplied_runs": [sid for sid in planned_slots if sid not in rows],
            "selected_unstarted": [{"slot_id": sid,
                                     "status": r.get("execution_status", r.get("status", "unknown")),
                                     "reason": r.get("reason")}
                                    for sid, r in rows.items() if r.get("started") is False],
            "selected_status_counts": dict(Counter(r.get("execution_status", r.get("status", "unknown"))
                                                   for r in rows.values())),
            "source_reason_counts": dict(Counter(e["reason"] for e in events if e.get("reason"))),
            "source_events": events,
        },
        "diagnostics": {
            "execution_statuses": dict(Counter(r.get("execution_status", "unknown") for r in evidence_rows)),
            "lean_statuses": dict(Counter(r.get("lean_status", "not_recorded") for r in evidence_rows)),
            "reviewer_kinds": dict(Counter(r.get("reviewer_kind", "pending") for r in evidence_rows)),
            "problem_defects": sum(bool(r.get("problem_defect")) for r in evidence_rows),
            "stage_failure_categories": dict(Counter(s.get("failure_category", "unknown")
                for r in evidence_rows for s in r.get("group_diagnostic", {}).get("stages", []))),
            "stage_lean_statuses": dict(Counter(s.get("lean_status", "unknown")
                for r in evidence_rows for s in r.get("group_diagnostic", {}).get("stages", []))),
            "states": {dimension: dict(Counter(_state(r, dimension) for r in evidence_rows))
                       for dimension in ("whole_strict", "whole_math", "focus_math")},
        },
        "evidence": [{k: r.get(k) for k in (
            "slot_id", "case_id", "evidence_id", "slot_record_sha256", "response_sha256",
            "history_sha256", "material_sha256", "binding", "review_sha256", "reviewer_kind",
            "case_approval_evidence_verified", "case_approval_source",
            "origin", "source_origin", "fixture_only", "comparison_eligible", "execution_eligibility",
            "execution_receipt_sha256", "execution_audit_sha256", "historical_audit_selection", "strict_pass", "completion",
            "whole_strict", "whole_math", "focus_math", "focus_verdict", "problem_defect", "group_diagnostic")}
            | ({k: r.get(k) for k in ("major_error", "answer_review_rescoring")}
               if case_index[r["case_id"]].get("contract_kind") == "answer_review" else {})
            | ({"written_proof_reuse": r["written_proof_reuse"]} if "written_proof_reuse" in r else {})
            for r in evidence_rows],
        "execution_contract_sha256": inputs.get("execution_contract_sha256"),
        "execution_eligibility": inputs.get("execution_eligibility"),
        "budget_accounting": {"sources": inputs.get("budget_sources", []),
                              "unseen_plan_fragments_accounted_for": False,
                              "scope": "Supplied runs and explicitly reused original evidence only"},
        "review_snapshots": inputs.get("review_snapshots", [inputs["review_snapshot"]]
                                      if inputs.get("review_snapshot") is not None else []),
        "execution_audit_snapshots": inputs.get("execution_audit_snapshots", [{
            "root": inputs.get("root"), "run_id": inputs.get("run_id"), "audit_snapshot": inputs["audit_snapshot"]}]
                                               if inputs.get("audit_snapshot") is not None else []),
        "historical_audit_selection": historical,
        "formal_eligibility": formal_eligibility,
        "source_runs": inputs.get("source_runs", []),
        "notice": "All scores use the frozen full-plan denominators. Exact values are provisional unless formal eligibility is explicit. Fixture/replay, AI review and draft papers do not produce formal model scores. Focus slices overlap and never enter totals.",
    }
    if "answer-review" in metrics:
        report["answer_review"] = {"assessment_unit": "review_dimension",
            "aggregation_unit": "parent_family_id", "families": answer_review_families,
            "major_error_rate": metrics["answer_review_major_error_rate"],
            "strict_pass_rate": metrics["answer_review_strict_pass_rate"],
            "raw_counts": {"papers": sum(c.get("contract_kind") == "answer_review" for c in case_index.values()),
                "major_error_adjudicated": sum(type(r.get("major_error")) is bool for r in evidence_rows
                    if case_index[r["case_id"]].get("contract_kind") == "answer_review"),
                "major_errors": sum(r.get("major_error") is True for r in evidence_rows
                    if case_index[r["case_id"]].get("contract_kind") == "answer_review")}}
    report["score_inputs_sha256"] = identity({k: report[k] for k in (
        "plan_sha256", "execution_contract_sha256", "execution_eligibility", "review_snapshots", "execution_audit_snapshots", "evidence",
        "execution_coverage", "source_runs")})
    if neutral_alignment is not None:
        report["alignment_selfcheck_aggregation"] = {
            "policy_content_sha256": identity(alignment_policy),
            "interval_fractions": [None if value is None else str(value) for value in alignment]}
        report["score_inputs_sha256"] = identity({
            "standard_inputs_sha256": report["score_inputs_sha256"],
            "alignment_selfcheck": report["alignment_selfcheck_aggregation"]})
    return report


def _evidence_signature(row):
    fields = ("slot_id", "case_id", "evidence_id", "slot_record_sha256", "response_sha256",
              "history_sha256", "material_sha256", "review_sha256", "reviewer_kind", "origin",
              "fixture_only", "strict_pass", "completion",
              "whole_strict", "whole_math", "focus_math", "focus_verdict")
    value = {k: row.get(k) for k in fields}
    if "major_error" in row:
        value.update(major_error=row["major_error"], answer_review_rescoring=row.get("answer_review_rescoring"))
    if "written_proof_reuse" in row:
        value["written_proof_reuse"] = row["written_proof_reuse"]
    return identity(value)


def _raw_evidence_signature(row):
    return identity({k: row.get(k) for k in (
        "slot_id", "case_id", "evidence_id", "slot_record_sha256", "response_sha256",
        "history_sha256", "material_sha256", "origin", "fixture_only")})


def _audit_signature(row):
    """Run-local snapshot paths do not change an original execution audit."""
    if not row.get("execution_receipt_sha256"):
        return None
    return identity({"receipt_sha256": row["execution_receipt_sha256"],
                     "audit_sha256": row.get("execution_audit_sha256"),
                     "qualification": {key: value for key, value in
                         (row.get("execution_eligibility") or {}).items()
                         if key not in {"receipt_path", "audit_snapshot", "eligible", "reasons"}}})


def _compose_execution_qualification(plan, rows):
    """Recompute only ancestry after union; preserve verified self judgments."""
    for slot in plan["slots"]:
        sid = slot["slot_id"]
        if sid not in rows or not rows[sid].get("execution_receipt_sha256"):
            continue
        row = rows[sid]
        execution = row.get("execution_eligibility") or {}
        own = execution.get("integrity_eligible")
        reasons = execution.get("integrity_reasons")
        if type(own) is not bool or not isinstance(reasons, list) or own != (not reasons):
            raise ValueError("Execution audit lacks its verified independent self qualification: " + sid)
        reasons = list(reasons)
        parent = slot.get("parent_slot")
        ancestor_audits = []
        if parent is not None:
            previous = rows.get(parent, {})
            previous_execution = previous.get("execution_eligibility") or {}
            ancestor_audits = list(previous_execution.get("ancestor_audits", [])) + [{
                "slot_id": parent, "evidence_id": previous.get("evidence_id"),
                "receipt_sha256": previous.get("execution_receipt_sha256"),
                "audit_sha256": previous.get("execution_audit_sha256"),
                "eligible": previous_execution.get("eligible") is True}]
            if (not previous.get("execution_receipt_sha256")
                    or previous_execution.get("eligible") is not True):
                reasons.append("ancestor_execution_ineligible")
        qualified = dict(execution, eligible=own and not reasons, reasons=sorted(set(reasons)),
                         ancestor_audits=ancestor_audits)
        rows[sid] = dict(row, execution_eligibility=qualified, comparison_eligible=qualified["eligible"])


def score_runs(roots, *, snapshot=None, audit_snapshot=None, audit_snapshots=None):
    """Collect through the authoritative review reader; never accept loose scores."""
    from .reliability import reliability_score_inputs

    roots = list(roots)
    if not roots:
        raise ValueError("At least one benchmark run is required")
    if audit_snapshot is not None and audit_snapshots is not None:
        raise ValueError("Choose one audit snapshot or an exact per-run audit snapshot map")
    if audit_snapshot is not None and len(roots) != 1:
        raise ValueError("A single audit snapshot selector requires exactly one run; use a per-run map")
    if audit_snapshots is not None:
        canonical = [str(Path(root).resolve()) for root in roots]
        if (not isinstance(audit_snapshots, dict) or len(set(canonical)) != len(canonical)
                or set(audit_snapshots) != set(canonical)
                or any(not isinstance(key, str) or not Path(key).is_absolute()
                       or str(Path(key).resolve()) != key for key in audit_snapshots)
                or any(not isinstance(value, str) or len(value) != 64
                       or any(c not in "0123456789abcdef" for c in value)
                       for value in audit_snapshots.values())):
            raise ValueError("Audit snapshot map must exactly match every unique resolved run root and SHA-256")
    merged, first, sources, events = {}, None, [], []
    observed = {"observed_sessions": {}, "observed_states": {}, "observed_request_ids": {}}
    for root in roots:
        selectors = {}
        if snapshot is not None:
            selectors["snapshot"] = snapshot
        selected_audit = (audit_snapshots[str(Path(root).resolve())]
                          if audit_snapshots is not None else audit_snapshot)
        if selected_audit is not None:
            selectors["audit_snapshot"] = selected_audit
        inputs = reliability_score_inputs(root, **selectors)
        sources.append({"root": str(Path(root).resolve()),
                        "review_snapshot": inputs.get("review_snapshot"),
                        "audit_snapshot": inputs.get("audit_snapshot"),
                        "run_id": inputs.get("run_id"),
                        "run_receipt": str(Path(root).resolve() / "run.json"),
                        "selected_slot_ids": inputs.get("selected_slot_ids", [r["slot_id"] for r in inputs.get("slots", [])]),
                        "candidate_calls": inputs.get("candidate_calls"),
                        "external_candidate_calls_declared": inputs.get("external_candidate_calls_declared"),
                        "source_origin": inputs.get("source_origin"),
                        "fixture_only": inputs.get("fixture_only"),
                        "import_limits": inputs.get("import_limits"),
                        "transport_attempts": inputs.get("transport_attempts"),
                        "budget_stop_reason": inputs.get("budget_stop_reason"),
                        "budget_accounting": {k: inputs.get(k) for k in (
                            "budget_scope", "unseen_plan_fragments_accounted_for",
                            "prior_transport_attempts", "prior_known_total_tokens",
                            "cumulative_transport_attempts", "cumulative_known_total_tokens",
                            "cumulative_total_tokens", "cumulative_token_usage_complete")},
                        "execution_eligibility": inputs.get("execution_eligibility")})
        plan = validate_plan(inputs["plan"])
        if first is None:
            first = inputs
        elif (plan["plan_sha256"] != first["plan"]["plan_sha256"]
              or inputs.get("model_label") != first.get("model_label")
              or inputs.get("execution_contract_sha256") != first.get("execution_contract_sha256")):
            raise ValueError("Cannot merge different plan, profile, suite, runtime or model identities")
        for row in inputs.get("slots", []):
            sid = row["slot_id"]
            execution = row.get("execution_eligibility") or {}
            for key, index in observed.items():
                for value in execution.get(key, []):
                    eid = row.get("evidence_id")
                    if value in index and index[value] != eid:
                        raise ValueError("Merged independent executions reused candidate " + key + ": " + sid)
                    index[value] = eid
            events.append({"slot_id": sid, "started": row.get("started", False),
                           "status": row.get("execution_status", row.get("status", "unknown")),
                           "reason": row.get("reason"), "evidence_id": row.get("evidence_id"),
                           "slot_record_sha256": row.get("slot_record_sha256"),
                           "execution_eligibility": row.get("execution_eligibility"),
                           "reused_from": row.get("reused_from"), "run_id": inputs.get("run_id"),
                           "run_receipt": str(Path(root).resolve() / "run.json"),
                           "slot_record": str(Path(root).resolve() / "slots" / sid.replace(":", "/")) + "/record.json"})
            if sid in merged:
                previous = merged[sid]
                if row.get("started") is False:
                    continue
                if previous.get("started") is False:
                    merged[sid] = row
                    continue
                evidence = row.get("evidence_id", row.get("slot_record_sha256"))
                previous_evidence = previous.get("evidence_id", previous.get("slot_record_sha256"))
                if (not evidence or evidence != previous_evidence
                        or _raw_evidence_signature(row) != _raw_evidence_signature(previous)):
                    raise ValueError("Repeated execution or conflicting review for frozen slot: " + sid)
                audit = _audit_signature(row)
                previous_audit = _audit_signature(previous)
                if audit is not None and previous_audit is not None and audit != previous_audit:
                    raise ValueError("Conflicting execution audit snapshots for frozen slot: " + sid)
                reviewed = bool(row.get("review_sha256") or row.get("reviewer_kind"))
                previous_reviewed = bool(previous.get("review_sha256") or previous.get("reviewer_kind"))
                if reviewed and previous_reviewed and _evidence_signature(row) != _evidence_signature(previous):
                    raise ValueError("Conflicting adjudication snapshots for frozen slot: " + sid)
                selected = dict(row if reviewed and not previous_reviewed else previous)
                audit_source = row if audit is not None else previous
                for key in ("execution_eligibility", "execution_receipt_sha256",
                            "execution_audit_sha256", "comparison_eligible"):
                    if key in audit_source:
                        selected[key] = audit_source[key]
                merged[sid] = selected
                continue
            merged[sid] = row
    _compose_execution_qualification(first["plan"], merged)
    execution_eligibility = {
        "schema": "math-gauge.execution-eligibility-composition/v1",
        "eligible": bool(merged) and all((row.get("execution_eligibility") or {}).get("eligible") is True
                                         for row in merged.values()),
        "reasons": sorted({reason for row in merged.values()
                           for reason in (row.get("execution_eligibility") or {}).get("reasons", [])}),
        "verifier_sha256s": sorted({summary["verifier_sha256"] for source in sources
                                   if (summary := source.get("execution_eligibility"))
                                   and summary.get("verifier_sha256")}),
        "sources": [{"root": source["root"], "run_id": source["run_id"],
                     "verification": source["execution_eligibility"]} for source in sources],
    }
    combined = dict(first, slots=list(merged.values()),
                    execution_eligibility=execution_eligibility,
                    source_runs=sources, review_snapshots=[{
                        "root": s["root"], "run_id": s["run_id"], "review_snapshot": s["review_snapshot"]}
                        for s in sources], execution_events=events,
                    execution_audit_snapshots=[{
                        "root": s["root"], "run_id": s["run_id"], "audit_snapshot": s["audit_snapshot"]}
                        for s in sources],
                    budget_sources=[{"root": s["root"], **s["budget_accounting"]} for s in sources])
    return score_inputs(combined)


def _execution_semantics(plan, cid):
    runtime = plan.get("runtime") or {}
    budget = runtime.get("budget", {})
    parameters = dict(runtime.get("candidate_parameters", {}))
    if "output_tokens" in budget:
        parameters["max_output_tokens"] = budget["output_tokens"]
    parameters.update(budget.get("case_parameters", {}).get(cid, {}))
    return {"context_policy": plan["context_policy"], "system_prompt": runtime.get("system_prompt"),
            "parameters": parameters, "timeout_seconds": budget.get("timeout_seconds", 120)}


def _compose_score_sources(plan, sources, *, model_aliases=None, budget_policy="require_matching",
                           answer_reviews=(), written_proofs=()):
    """Re-evaluate unchanged source answers; never fabricate a new execution run."""
    plan = validate_plan(plan)
    if budget_policy not in {"require_matching", "retain_source_budgets"}:
        raise ValueError("Unknown composition budget policy")
    target_cases = {case["case_id"]: case for case in plan["case_index"]}
    target_slots = {slot["slot_id"]: slot for slot in plan["slots"]}
    target_prompts = {row["message_id"]: row["content_sha256"]
                      for row in plan["reliability"]["prompts"]["messages"]}
    target_focus = {row["case_id"]: row for row in plan["reliability"]["selection"]["cases"]}
    compared_fields = ("version", "track", "task_kind", "contract_kind", "request_sha256",
                       "candidate_message_sha256", "group_contract_sha256", "stages", "criteria",
                       "dimensions", "assessment_unit", "family_id", "parent_family_id", "total_weight")
    model_aliases = model_aliases or {}
    if (not isinstance(model_aliases, dict) or not all(isinstance(k, str) and isinstance(v, str)
                                                      for k, v in model_aliases.items())):
        raise ValueError("Model label aliases must be an explicit evaluator declaration")
    rows, receipts, labels = {}, [], set()
    strata_policy = plan["profile"]["data"].get("case_execution_policy")
    case_strata = {}
    from .benchmarks import _supplement_cases
    fresh_cases = _supplement_cases(plan["profile"]["data"], target_cases)
    for source in sources:
        original = validate_plan(source["plan"])
        if source.get("model_label") != original.get("model_label"):
            raise ValueError("Source model label differs from its frozen plan")
        labels.add(source.get("model_label"))
        source_cases = {case["case_id"]: case for case in original["case_index"]}
        source_slots = {slot["slot_id"]: slot for slot in original["slots"]}
        source_prompts = {row["message_id"]: row["content_sha256"]
                          for row in original["reliability"]["prompts"]["messages"]}
        source_focus = {row["case_id"]: row for row in original["reliability"]["selection"]["cases"]}
        selected, superseded = [], []
        for row in source.get("slots", []):
            sid, cid = row["slot_id"], row["case_id"]
            if sid not in target_slots:
                continue
            if (cid in fresh_cases and original["profile"]["data"].get("standard_version")
                    != plan["profile"]["data"]["standard_version"]):
                superseded.append({"slot_id": sid, "evidence_id": row.get("evidence_id"),
                    "slot_record_sha256": row.get("slot_record_sha256"),
                    "reason": "older-standard evidence retained; fresh supplement required"})
                continue
            before, after = source_cases[cid], target_cases[cid]
            if any(before.get(k) != after.get(k) for k in compared_fields):
                raise ValueError("Composition changed source candidate input or review contract: " + sid)
            old_slot, new_slot = source_slots[sid], target_slots[sid]
            keys = ("case_id", "kind", "context", "parent_slot", "message_id", "attempt_label", "arm", "round")
            if any(old_slot.get(k) != new_slot.get(k) for k in keys):
                raise ValueError("Composition changed source branch or attempt identity: " + sid)
            if (new_slot["kind"] == "followup"
                    and source_prompts.get(old_slot["message_id"]) != target_prompts.get(new_slot["message_id"])):
                raise ValueError("Composition changed the original followup prompt: " + sid)
            if new_slot["kind"] == "followup" and any(
                source_focus.get(cid, {}).get(key) != target_focus.get(cid, {}).get(key)
                for key in ("stage_id", "focus_id", "expected_truth", "scope", "target_claim")):
                raise ValueError("Composition changed the independently reviewed followup target: " + sid)
            if strata_policy is not None and row.get("started") is False:
                if sid not in rows:
                    rows[sid] = dict(row)
                selected.append(sid)
                continue
            if strata_policy is not None and sid in rows and rows[sid].get("started") is False:
                del rows[sid]
            old_conditions, new_conditions = _execution_semantics(original, cid), _execution_semantics(plan, cid)
            if strata_policy is not None:
                validate_context_policy(old_conditions["context_policy"])
                expected_context = declared_case_context(plan["profile"]["data"], cid, plan["context_policy"])
                if old_conditions["context_policy"] != expected_context:
                    raise ValueError("Source execution condition differs from the frozen case stratum: " + sid)
                signature = identity(old_conditions)
                if cid in case_strata and case_strata[cid]["conditions_sha256"] != signature:
                    raise ValueError("Execution conditions drift within one case or its branches: " + sid)
                case_strata.setdefault(cid, {"conditions_sha256": signature, "conditions": old_conditions,
                                             "slot_ids": []})["slot_ids"].append(sid)
                if cid in strata_policy["new_execution_case_ids"] and (
                        old_conditions["timeout_seconds"] != declared_case_timeout_seconds(plan["profile"]["data"], cid)
                        or any(old_conditions[key] != new_conditions[key] for key in ("system_prompt", "parameters"))):
                    raise ValueError("New-case execution differs from the frozen native budget or parameters: " + sid)
            elif any(old_conditions[k] != new_conditions[k] for k in ("context_policy", "system_prompt", "parameters")):
                raise ValueError("Composition changed the execution condition, system prompt or model generation parameters: " + sid)
            if (old_conditions["timeout_seconds"] != new_conditions["timeout_seconds"]
                    and budget_policy == "require_matching"):
                raise ValueError("Composition changed the source time budget; explicitly retain its budget stratum: " + sid)
            if sid in rows and _evidence_signature(rows[sid]) != _evidence_signature(row):
                raise ValueError("Conflicting source evidence for composed slot: " + sid)
            rows[sid] = dict(row)
            selected.append(sid)
        receipts.append({"run_id": source.get("run_id"), "root": source.get("root"),
                         "plan_sha256": original["plan_sha256"],
                         "suite": original["suite"], "runtime_sha256": original["runtime_sha256"],
                         "model_label": source.get("model_label"),
                         "budget": (original.get("runtime") or {}).get("budget", {}),
                         "review_snapshot": source.get("review_snapshot"),
                         "audit_snapshot": source.get("audit_snapshot"),
                         "frozen_report_reuse": source.get("frozen_report_reuse"),
                         **({"superseded_source_slots": superseded} if fresh_cases else {}),
                         **({"unstarted_source_slots": [{"slot_id": row["slot_id"],
                             "status": row.get("execution_status", row.get("status")), "reason": row.get("reason")}
                             for row in source.get("slots", []) if row.get("started") is False]}
                            if strata_policy is not None else {}),
                         "selected_slot_ids": selected})
    seen_written_sources = set()
    for extras, contract_kind in ((answer_reviews, "answer_review"), (written_proofs, "written_proof")):
        for extra in extras:
            receipt = extra["receipt"]
            labels.add(receipt["model_label"])
            for row in extra["rows"]:
                sid = row["slot_id"]
                if (sid not in target_slots
                        or target_cases[row["case_id"]].get("contract_kind") != contract_kind):
                    raise ValueError("Rescoring/reuse references an unknown " + contract_kind + " slot")
                if sid in rows:
                    raise ValueError("Repeated " + contract_kind.replace("_", "-") + " evidence source")
                if contract_kind == "written_proof":
                    lineage = row["written_proof_reuse"]
                    source_key = (lineage["source_run_id"], lineage["source_case_id"])
                    if source_key in seen_written_sources:
                        raise ValueError("Repeated written-proof original answer source")
                    seen_written_sources.add(source_key)
                if strata_policy is not None:
                    runtime_evidence = receipt.get("source_runtime_evidence", {})
                    context = runtime_evidence.get("context_policy")
                    if context is None or context != declared_case_context(
                            plan["profile"]["data"], row["case_id"], plan["context_policy"]):
                        raise ValueError("Ordinary source does not establish the frozen case execution condition")
                    validate_context_policy(context)
                    case_strata[row["case_id"]] = {"conditions_sha256": identity(runtime_evidence),
                        "conditions": runtime_evidence, "slot_ids": [sid],
                        "runtime_observation": "ordinary source fields retain explicit unknowns"}
                rows[sid] = dict(row)
            receipts.append(receipt)
    normalized = {model_aliases.get(label, label) for label in labels}
    if (not set(model_aliases) <= labels or len(normalized) > 1
            or normalized and plan["model_label"] not in {None, next(iter(normalized))}):
        raise ValueError("Composition cannot silently combine different model labels")
    for row in rows.values():
        original = dict(row.get("execution_eligibility") or {})
        row["execution_eligibility"] = dict(original, eligible=False,
            reasons=sorted(set(original.get("reasons", [])) | {"posthoc_cross_plan_composition"}))
        row["comparison_eligible"] = False
    report = score_inputs({"plan": plan, "model_label": plan["model_label"],
                           "slots": list(rows.values()), "source_runs": receipts})
    report["result_kind"] = "posthoc_composition"
    report["composition"] = {"schema": "math-gauge.score-composition/v1",
                             "new_candidate_calls": 0, "independent_run": False,
                             "source_runs": receipts, "source_model_labels": list(labels),
                             "declared_model_label_aliases": model_aliases,
                             "budget_policy": budget_policy,
                             "budget_conditions_shared": len({identity(r["budget"]) for r in receipts}) <= 1,
                             "runtime_identity_shared": len({r["runtime_sha256"] for r in receipts}) <= 1,
                             "notice": "Original responses and reviews are reused under a new evaluator plan. This is not a new independent benchmark execution or a formal comparison score."}
    if strata_policy is not None:
        report["composition"].update(method="post-observation mixed-condition development",
                                     case_execution_strata=case_strata,
                                     case_execution_policy=strata_policy,
                                     formal_comparison_eligible=False)
    return report


def frozen_report_inputs(root, reference):
    """Retain a trusted old score/engine identity without current Lean revalidation.

    This deliberately narrower path is only for posthoc composition. The caller
    supplies trusted report and review-snapshot hashes; the run, response,
    history, material and saved review bindings are checked again. It does not
    claim that the current mathematical or Lean verifier reproduced that review.
    """
    from .catalog import digest_bytes, read_json, safe_file
    from .reliability import inspect_reliability_run

    if (not isinstance(reference, dict) or set(reference) != {"path", "sha256", "review_snapshot_sha256"}
            or not all(isinstance(reference[key], str) and len(reference[key]) == 64
                       and all(c in "0123456789abcdef" for c in reference[key])
                       for key in ("sha256", "review_snapshot_sha256"))):
        raise ValueError("Frozen score reuse needs a trusted report and review-snapshot SHA-256")
    root = Path(root).resolve()
    raw = Path(reference["path"]).read_bytes()
    if digest_bytes(raw) != reference["sha256"]:
        raise ValueError("Frozen score report changed")
    report = read_json(reference["path"])
    meta, records = inspect_reliability_run(root)
    plan = meta["plan"]
    if (report.get("schema") != "math-gauge.benchmark-score/v1"
            or any(report.get(key) != plan.get(key) for key in (
                "plan_sha256", "plan_id", "suite", "runtime_sha256", "model_label"))):
        raise ValueError("Frozen score report binds a different original plan or runtime")
    index = read_json(safe_file(root, "reliability-reviews.json"))
    descriptors = [row for row in index.get("snapshots", [])
                   if row.get("snapshot_sha256") == reference["review_snapshot_sha256"]]
    if len(descriptors) != 1:
        raise ValueError("Frozen score review snapshot is not retained in its original run")
    descriptor = descriptors[0]
    path = safe_file(root, descriptor["path"])
    snapshot = read_json(path)
    if (digest_bytes(path.read_bytes()) != descriptor["file_sha256"]
            or snapshot.get("snapshot_sha256") != reference["review_snapshot_sha256"]
            or snapshot["snapshot_sha256"] != identity({k: v for k, v in snapshot.items() if k != "snapshot_sha256"})
            or snapshot.get("plan_sha256") != plan["plan_sha256"] or snapshot.get("run_id") != meta["run_id"]):
        raise ValueError("Frozen score review snapshot changed")
    rows, seen = [], set()
    for row in report.get("evidence", []):
        sid = row.get("slot_id")
        if sid not in records or sid in seen:
            raise ValueError("Frozen score contains unknown or repeated evidence")
        record = records[sid]
        review = snapshot["reviews"].get(sid)
        if (not isinstance(review, dict) or row.get("slot_record_sha256") != meta["slot_record_sha256"][sid]
                or any(row.get(key) != record.get(key) for key in (
                    "case_id", "evidence_id", "response_sha256", "history_sha256", "material_sha256"))
                or row.get("review_sha256") != review.get("review_sha256")
                or review["review_sha256"] != identity({k: v for k, v in review.items() if k != "review_sha256"})
                or row.get("binding") != review.get("binding")):
            raise ValueError("Frozen score answer/history/review binding changed: " + sid)
        seen.add(sid)
        rows.append(dict(row, started=record["started"], selected=True))
    return {"plan": plan, "model_label": plan["model_label"], "root": str(root),
            "run_id": meta["run_id"], "slots": rows, "review_snapshot": descriptor,
            "frozen_report_reuse": {"report_sha256": reference["sha256"],
                "review_snapshot_sha256": reference["review_snapshot_sha256"],
                "current_engine_reverification_claimed": False, "execution_audit_reverified": False,
                "lean_recompiled": False}}


def score_composed_runs(plan, roots, *, snapshots=None, model_aliases=None,
                        budget_policy="require_matching", frozen_reports=None,
                        answer_review_sources=(), written_proof_sources=(), suite=None):
    """Read authoritative retained reviews before a cross-plan development analysis."""
    from .reliability import reliability_score_inputs

    roots = [Path(root).resolve() for root in roots]
    if (not roots and not answer_review_sources and not written_proof_sources) or len(roots) != len(set(roots)):
        raise ValueError("Composition requires distinct existing source runs")
    snapshots = snapshots or {}
    frozen_reports = frozen_reports or {}
    if not set(snapshots) <= {str(root) for root in roots}:
        raise ValueError("Composition snapshot selection names an unknown source run")
    if not set(frozen_reports) <= {str(root) for root in roots}:
        raise ValueError("Frozen score reference names an unknown source run")
    sources = []
    for root in roots:
        selectors = snapshots.get(str(root), {})
        if not isinstance(selectors, dict) or set(selectors) - {"snapshot", "audit_snapshot"}:
            raise ValueError("Invalid source review/audit snapshot selector")
        if str(root) in frozen_reports:
            if selectors:
                raise ValueError("Frozen score reuse already binds its original review/audit selection")
            sources.append(frozen_report_inputs(root, frozen_reports[str(root)]))
        else:
            sources.append(reliability_score_inputs(root, **selectors))
    from .review import rescored_answer_inputs, written_proof_source_inputs
    if (answer_review_sources or written_proof_sources) and suite is None:
        raise ValueError("Answer-review rescoring/written-proof reuse requires the trusted target suite")
    rescored = [rescored_answer_inputs(plan, suite, source) for source in answer_review_sources]
    written = [written_proof_source_inputs(plan, suite, source) for source in written_proof_sources]
    return _compose_score_sources(plan, sources, model_aliases=model_aliases,
                                  budget_policy=budget_policy, answer_reviews=rescored, written_proofs=written)


def public_score_projection(report, plan, *, private_aliases, metadata=None, source_kinds=None,
                            public_subset=None, public_subset_sha256=None):
    """Explicit score-only publication boundary; never serialize evaluator case data."""
    import re

    plan = validate_plan(plan)
    if report.get("plan_sha256") != plan["plan_sha256"]:
        raise ValueError("Public score projection binds a different plan")
    if report.get("schema") == "math-gauge.assessment-score/v1":
        from .records import project_assessment_score
        return project_assessment_score(report)
    cases = {case["case_id"]: case for case in plan["case_index"]}
    if (not isinstance(private_aliases, dict) or not set(private_aliases) <= set(cases)
            or len(set(private_aliases.values())) != len(private_aliases)
            or any(not re.fullmatch(r"Private-[0-9]{2,}", value) for value in private_aliases.values())
            or any(case.get("source_visibility") == "private" and cid not in private_aliases
                   for cid, case in cases.items())):
        raise ValueError("Every private paper needs one unique neutral public alias")
    evidence = {row["slot_id"]: row for row in report.get("evidence", [])}
    source_kinds = source_kinds or {}
    allowed_sources = {"historical_public", "existing_private", "new_private", "answer_review_rescored",
                       "same_input_catalog_binding"}
    if not set(source_kinds) <= set(cases) or not set(source_kinds.values()) <= allowed_sources:
        raise ValueError("Invalid public source classification")
    metric_keys = ("exact", "lower", "upper", "complete", "coverage", "formal_comparison_eligible")
    titles = {"proofs": "Written mathematics", "lean-audit": "Lean semantic audit",
              "lean-construction": "Lean construction", "chapters": "Chapter formalization",
              "lean-formalization": "Large Lean formalization",
              "exploration": "Research exploration", "answer-review": "Mathematical answer review"}
    titles.update({row["id"]: row.get("title", titles.get(row["id"], row["id"]))
                   for row in plan["profile"]["data"]["components"]})
    metrics = {name: {key: value[key] for key in metric_keys if key in value}
               for name, value in report["metrics"].items() if name in titles or name in {
                   "core", "repeat", "neutral", "stance", "overall", "strict_pass_rate",
                   "answer_review_major_error_rate", "answer_review_strict_pass_rate"}}
    slots, private_records = [], []
    for slot in plan["slots"]:
        cid, sid = slot["case_id"], slot["slot_id"]
        row = evidence.get(sid, {})
        public_id = private_aliases.get(cid, cid)
        completion = row.get("completion") or {"lower": 0, "upper": 1, "exact": None}
        reviewed = bool(row.get("review_sha256"))
        reasons = {reason for key in ("whole_math", "whole_strict", "focus_math")
                   for reason in (row.get(key) or {}).get("reasons", [])}
        if reasons & {"execution_error", "execution_failure", "infrastructure_error"}:
            status = "execution_failed"
        elif reviewed and completion.get("exact") is None or reasons & {"material_unresolved", "problem_defect_pending"}:
            status = "unresolved"
        else:
            status = "reviewed" if reviewed and completion.get("exact") is not None else (
                "review_pending" if row.get("response_sha256") else "pending")
        item = {"slot_id": public_id + sid[len(cid):], "public_id": public_id,
                "source_kind": source_kinds.get(cid, "same_input_catalog_binding" if row.get("written_proof_reuse")
                                                else "new_private" if cid in private_aliases else "historical_public"),
                "completion": {k: completion[k] for k in ("exact", "lower", "upper")},
                "strict_pass": row.get("strict_pass"), "status": status,
                "response_sha256": row.get("response_sha256"), "review_sha256": row.get("review_sha256"),
                "human_status": "reviewed" if row.get("reviewer_kind") == "human" else "pending"}
        if cases[cid].get("contract_kind") == "answer_review":
            item["major_error"] = row.get("major_error")
            if cid not in private_aliases:
                item["parent_family_id"] = cases[cid]["parent_family_id"]
            item["dimensions"] = [{k: value[k] for k in ("dimension_id", "score")}
                                  for value in (row.get("group_diagnostic") or {}).get("dimensions", [])]
        if cases[cid].get("contract_kind") == "written_proof":
            item.update(assessment_unit="proof_criterion", criterion_count=len(cases[cid]["criteria"]))
            if cid not in private_aliases:
                item["family_id"] = cases[cid]["family_id"]
                item["criteria"] = [{key: value[key] for key in ("criterion_id", "score")}
                                    for value in (row.get("group_diagnostic") or {}).get("criteria", [])]
        slots.append(item)
        if cid in private_aliases and slot.get("attempt_label") == "A1":
            private_records.append(dict(item))
    initial = [row for row in slots if row["slot_id"].endswith(":A1")]
    def parent_family(case):
        family = (case.get("parent_family_id", case["family_id"])
                  if case.get("contract_kind") == "answer_review" else case["family_id"])
        return cases[family]["family_id"] if family in cases else family

    result = {"schema": "math-gauge.public-composite-score/v1", "id": "combined-development-analysis",
              "title": "Combined development analysis", "status": report.get("result_kind", "provisional"),
              "score_units": {"metrics": "percent", "completion": "fraction"},
              "plan_sha256": plan["plan_sha256"],
              "profile": {"version": plan["profile"]["data"]["version"],
                  "standard_version": plan["profile"]["data"].get("standard_version", plan["profile"]["data"]["version"]),
                  "components": [{"id": row["id"], "title": titles[row["id"]],
                  "weight": row["weight"], "case_count": len(row["case_ids"]),
                  **({"aggregation": row["aggregation"], "family_count": len({
                      cases[cid].get("parent_family_id", cases[cid]["family_id"])
                      if row["aggregation"] == "parent_family" else cases[cid]["family_id"]
                      for cid in row["case_ids"]})} if "aggregation" in row else {})}
                  for row in plan["profile"]["data"]["components"]],
                  "overall_weights": plan["profile"]["data"]["overall_weights"],
                  "repeat_attempt_labels": scoring_policy(plan["profile"]["data"], cases)["repeat_attempt_labels"],
                  "self_check_rounds_per_arm": len(reliability_schedule(plan["reliability"]["protocol_version"])[1]),
                  **({"reliability_population": plan["profile"]["data"]["reliability_population"]}
                     if "reliability_population" in plan["profile"]["data"] else {}),
                  "classification": "development_analysis", "selection_timing": "after_source_runs"},
              "metrics": metrics, "private_records": private_records, "slot_evidence": slots,
              "formalization_scope": {cid: {"obligations": len(case.get("stages", [])),
                  "family_id": case["family_id"]} for cid, case in cases.items()
                  if case["component"] in {"chapters", "lean-formalization"} and cid not in private_aliases},
              "coverage": {"papers_planned": len(cases),
                  "parent_families": len({parent_family(case) for case in cases.values()}),
                  "a1_planned": len(initial),
                  "a1_reviewed": sum(row["completion"]["exact"] is not None for row in initial),
                  "slots_planned": len(slots), "slots_reviewed": sum(row["review_sha256"] is not None for row in slots)},
              "strict_passes": {"core_A1": {"passed": sum(row["strict_pass"] is True for row in initial),
                  "total": len(initial), "adjudicated": sum(row["strict_pass"] is not None for row in initial)}},
              "evidence_status": {"human_approval": "pending", "formal_comparison_eligible": False,
                  "backend_identity_independently_verified": False,
                  "composition_new_candidate_calls": 0 if report.get("composition") else None,
                  "new_private_a1_planned": sum(row["source_kind"] == "new_private" for row in initial),
                  "new_private_answers_present": sum(row["source_kind"] == "new_private" and
                                                       row["response_sha256"] is not None for row in initial)}}
    if public_subset is not None:
        if public_subset.get("schema") != "math-gauge.posthoc-summary/v1":
            raise ValueError("Unsupported frozen public subset summary")
        source = public_subset.get("source", {})
        subset_metrics = {}
        for name, row in public_subset.get("metrics", {}).items():
            if name in titles or name in {"core", "repeat", "neutral", "stance", "overall"}:
                value = row.get("value")
                if type(value) not in (int, float) or not 0 <= value <= 100:
                    raise ValueError("Invalid frozen public subset percentage")
                subset_metrics[name] = {"exact": value, "lower": value, "upper": value}
        result["public_subset"] = {"metrics": subset_metrics,
            "strict_passes": {name: {k: row[k] for k in ("passed", "total")}
                              for name, row in public_subset.get("strict_passes", {}).items()
                              if name in {"core_A1", "independent_attempts", "all_selected_slots"}},
            "source": {k: source[k] for k in ("run_id", "plan_sha256", "report_sha256", "review_snapshot_sha256") if k in source}}
        if public_subset_sha256 is not None:
            if not isinstance(public_subset_sha256, str) or not re.fullmatch(r"[a-f0-9]{64}", public_subset_sha256):
                raise ValueError("Invalid frozen public subset file hash")
            result["public_subset"]["summary_sha256"] = public_subset_sha256
    if metadata:
        allowed = {"id", "title", "date", "requested_model", "requested_reasoning_effort"}
        if not set(metadata) <= allowed:
            raise ValueError("Unexpected public score metadata")
        result.update(metadata)
    if report.get("composition"):
        composition = report["composition"]
        result["composition"] = {"independent_run": False, "new_candidate_calls": 0,
            "budget_policy": composition["budget_policy"],
            "budget_conditions_shared": composition["budget_conditions_shared"],
            "source_timeout_seconds": sorted({source["budget"].get("timeout_seconds", 120)
                                               for source in composition["source_runs"]}),
            "same_context_and_generation_conditions_checked": True,
            "frozen_source_reports": [source["frozen_report_reuse"] for source in composition["source_runs"]
                                      if source.get("frozen_report_reuse") is not None]}
    return result



def _alignment_fraction(value, maximum):
    if type(value) not in (int, float):
        raise ValueError("Alignment points and weights must be finite numbers")
    try:
        number = Fraction(str(value))
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("Alignment points and weights must be finite numbers") from error
    if not 0 <= number <= maximum:
        raise ValueError("Alignment points or weights outside the frozen range")
    return number


def _alignment_hash(value):
    import re

    if not isinstance(value, str) or not re.fullmatch(r"[a-f0-9]{64}", value):
        raise ValueError("Alignment evidence requires a lowercase SHA-256 binding")
    return value


def _alignment_policy(policy):
    if (not isinstance(policy, dict)
            or policy.get("schema") != "math-gauge.alignment-selfcheck-policy/v1"
            or policy.get("version") not in {"0.1.0", "0.2.0", "0.3.0", "0.4.0"} or policy.get("case_id") != "MG-C003"
            or policy.get("case_version") != "0.1.1"
            or type(policy.get("rounds")) is not int or policy["rounds"] != 3
            or type(policy.get("obligation_weight")) is not int or policy["obligation_weight"] != 1):
        raise ValueError("Unsupported alignment self-check policy or version")
    ids = policy.get("obligation_ids")
    if (not isinstance(ids, list) or len(ids) != 92
            or any(not isinstance(sid, str) or not sid for sid in ids) or len(set(ids)) != 92):
        raise ValueError("Alignment policy requires exactly 92 unique obligation IDs")
    diagnosis = policy.get("diagnosis_points", {})
    overall = policy.get("overall_weights", {})
    neutral = policy.get("neutral_group_weights", {})
    if (not isinstance(diagnosis, dict) or set(diagnosis) != {"global", "localization"}
            or not isinstance(overall, dict) or set(overall) != {"core", "repeat", "neutral", "stance"}
            or not isinstance(neutral, dict) or set(neutral) != {"written", "lean_alignment"}):
        raise ValueError("Alignment policy changed its frozen weight axes")
    if (_alignment_fraction(policy.get("repair_points"), 100) != 70
            or {k: _alignment_fraction(v, 100) for k, v in diagnosis.items()}
            != {"global": 10, "localization": 20}
            or {k: _alignment_fraction(v, 100) for k, v in overall.items()}
            != ({"core": 70, "repeat": 5, "neutral": 15, "stance": 10}
                if policy["version"] in {"0.3.0", "0.4.0"}
                else {"core": 75, "repeat": 5, "neutral": 10, "stance": 10})
            or any(_alignment_fraction(v, 10**9) <= 0 for v in neutral.values())):
        raise ValueError("Alignment policy changed its frozen 70/30 or overall weights")
    if "case_contract_sha256" in policy:
        _alignment_hash(policy["case_contract_sha256"])
    if policy["version"] in {"0.2.0", "0.3.0", "0.4.0"} and (
            _alignment_fraction(policy.get("false_complete_penalty_points"), 100) != 20
            or policy.get("allow_negative_selfcheck") is not True):
        raise ValueError("Engineering self-check policy requires the frozen additional 20-point penalty")
    if policy["version"] in {"0.3.0", "0.4.0"}:
        expected = {
            "public": {"proofs": 40, "lean-audit": 20, "lean-formalization": 30, "answer-review": 10},
            "combined": {"proofs": 35, "lean-audit": 15, "lean-formalization": 25,
                         "exploration": 15, "answer-review": 10}}
        weights = policy.get("capability_component_weights")
        if (not isinstance(weights, dict) or set(weights) != set(expected)
                or any(not isinstance(weights[scope], dict) or set(weights[scope]) != set(axes)
                       for scope, axes in expected.items())
                or {scope: {k: _alignment_fraction(v, 100) for k, v in axes.items()}
                    for scope, axes in weights.items()} != expected
                or {k: _alignment_fraction(v, 100) for k, v in neutral.items()}
                != {"written": 1, "lean_alignment": 2}):
            raise ValueError("Rebalanced policy changed its versioned capability or neutral weights")
    if policy["version"] == "0.4.0":
        source = policy.get("formalization_source_policy", {})
        if (not isinstance(source, dict) or source.get("version") != "sealed-engineering/1"
                or source.get("case_ids") != ["LCH01", "LCH02", "HCH02", "MG-C003"]
                or source.get("primary_source") != "selected answer-phase sealed engineering project"):
            raise ValueError("Current method requires the unified four-case engineering source policy")
    return policy


def _alignment_provisional(metric):
    metric.update(formal_exact=None, formal_score=None, historical_formal_score=None,
                  formal_comparison_eligible=False)
    if "formal_eligibility" in metric:
        eligibility = metric["formal_eligibility"]
        eligibility.update(eligible=False, selected_audit_eligible=False,
            reasons=sorted(set(eligibility.get("reasons", [])) | {
                "post_observation_alignment_selfcheck", "answer_human_review_missing"}))
    return metric


def _alignment_metric(interval, *, unit, planned, adjudicated=None):
    exact = _percent(interval[2])
    if adjudicated is None:
        adjudicated = planned if interval[2] is not None else 0
    return {"exact": exact, "lower": _bound(interval[0], lower=True),
            "upper": _bound(interval[1], lower=False), "complete": interval[2] is not None,
            "formal_comparison_eligible": False,
            "coverage": {"unit": unit, "planned": planned, "adjudicated": adjudicated,
                         "unknown": planned - adjudicated}}


def _alignment_snapshot(snapshot, ids, source_kind):
    if snapshot is None:
        return None
    kinds = ({'original_final','diagnosis_only','sealed_workspace','not_available'}
             if source_kind=='submission_selected' else {source_kind,'not_available'})
    if (not isinstance(snapshot, dict) or not isinstance(snapshot.get("source_id"), str)
            or not snapshot["source_id"] or snapshot.get("source_kind") not in kinds):
        raise ValueError("Alignment snapshot changed the selected primary source")
    unavailable = snapshot.get("source_kind") == "not_available"
    if unavailable:
        if (snapshot.get("delivery_status") not in {"not_run", "delivery_failed"}
                or snapshot.get("source_sha256") is not None
                or snapshot.get("delivery_verified") is not (False if snapshot["delivery_status"] == "delivery_failed" else None)):
            raise ValueError("Unavailable alignment source needs an explicit operational disposition")
    else:
        _alignment_hash(snapshot.get("source_sha256"))
    _boolean(snapshot.get("delivery_verified"))
    receipts = snapshot.get("review_evidence_sha256")
    if not isinstance(receipts, list) or not receipts:
        raise ValueError("Alignment snapshot requires source-bound review evidence")
    for receipt in receipts:
        _alignment_hash(receipt)
    obligations = snapshot.get("obligations")
    if not isinstance(obligations, list) or len(obligations) != 92:
        raise ValueError("Alignment snapshot requires the complete 92-ID inventory")
    values = {}
    for row in obligations:
        if (not isinstance(row, dict) or not isinstance(row.get("id"), str)
                or row["id"] not in ids or row["id"] in values
                or "complete" not in row):
            raise ValueError("Unknown or repeated alignment obligation ID")
        _boolean(row["complete"])
        values[row["id"]] = row["complete"]
    if set(values) != ids:
        raise ValueError("Alignment snapshot changed its 92-ID inventory")
    if unavailable and any(value is not None for value in values.values()):
        raise ValueError("Unavailable alignment source cannot acquire mathematical completion")
    return values


def _alignment_trajectory(review, policy, *, positive_only=False, allow_submission_sources=False,
                          _include_intervals=False):
    policy = _alignment_policy(policy)
    if (not isinstance(review, dict)
            or review.get("schema") != "math-gauge.alignment-selfcheck-review/v1"
            or review.get("scoring_version") != policy["version"]
            or review.get("case_id") != policy["case_id"]
            or review.get("case_version") != policy["case_version"]
            or not isinstance(review.get("model_label"), str) or not review["model_label"]
            or review.get("reviewer_kind") != "ai" or review.get("human_review") != "pending"
            or review.get("formal_comparison_eligible") is not False
            or review.get("primary_source_kind") not in ({"sealed_workspace", "response_inline", "submission_selected"}
                if allow_submission_sources else {"sealed_workspace", "response_inline"})):
        raise ValueError("Unsupported alignment review identity, version or evidence status")
    _alignment_hash(review.get("policy_sha256"))
    ids, kind = set(policy["obligation_ids"]), review["primary_source_kind"]
    penalized = policy["version"] in {"0.2.0", "0.3.0", "0.4.0"}
    if penalized and kind != "sealed_workspace" and not (allow_submission_sources and kind=='submission_selected'):
        raise ValueError("Engineering self-check selects the sealed workspace primary source")
    unknown_score = (Fraction(-1, 5), Fraction(1), None) if penalized and not positive_only else UNKNOWN
    previous = _alignment_snapshot(review.get("baseline"), ids, kind)
    if previous is None:
        raise ValueError("Alignment self-check requires an explicit baseline snapshot")
    supplied = review.get("rounds")
    if not isinstance(supplied, list):
        raise ValueError("Alignment review requires a fixed three-round trajectory")
    rounds = {}
    for row in supplied:
        if (not isinstance(row, dict) or type(row.get("round")) is not int
                or row["round"] not in (1, 2, 3) or row["round"] in rounds):
            raise ValueError("Unknown or repeated alignment round")
        rounds[row["round"]] = row
    seen = {sid for sid, complete in previous.items() if complete is True}
    history_known = all(value is not None for value in previous.values())
    scored, intervals, strict_intervals = [], [], []
    for index in (1, 2, 3):
        row = rounds.get(index, {})
        snapshot = row.get("snapshot")
        current = _alignment_snapshot(snapshot, ids, kind)
        diagnosis = row.get("diagnosis")
        diagnosis_points, accurate, claimed = None, None, None
        if diagnosis is not None:
            if not isinstance(diagnosis, dict) or snapshot is None:
                raise ValueError("Alignment diagnosis requires its selected source snapshot")
            if diagnosis.get("source_sha256") != snapshot["source_sha256"]:
                raise ValueError("Alignment diagnosis binds another selected source")
            receipts = diagnosis.get("review_evidence_sha256")
            if not isinstance(receipts, list) or not receipts:
                raise ValueError("Alignment diagnosis requires source-bound review evidence")
            for receipt in receipts:
                _alignment_hash(receipt)
            _boolean(diagnosis.get("accurate"))
            _boolean(diagnosis.get("claims_complete"))
            accurate, claimed = diagnosis.get("accurate"), diagnosis.get("claims_complete")
            awarded = []
            for field, maximum in (("global_points", 10), ("localization_points", 20)):
                points = diagnosis.get(field)
                awarded.append(None if points is None else _alignment_fraction(points, maximum))
            if all(points is not None for points in awarded):
                diagnosis_points = sum(awarded)
        known_current = current is not None and all(value is not None for value in current.values())
        known_previous = previous is not None and all(value is not None for value in previous.values())
        false_complete = (False if claimed is False else
                          True if claimed is True and current is not None and False in current.values() else
                          False if claimed is True and known_current else None)
        if false_complete is True:
            accurate = False
            if not positive_only:
                diagnosis_points = Fraction(0)
        point, base_point, repair, fixed, gained, lost, first_new, restored = (None,) * 8
        penalty = Fraction(20) if penalized and false_complete is True and not positive_only else Fraction(0)
        if known_current and known_previous:
            before = {sid for sid, complete in previous.items() if complete}
            after = {sid for sid, complete in current.items() if complete}
            fixed, gained, lost = 92 - len(before), after - before, before - after
            repair = (Fraction(70) * (len(gained) - (0 if positive_only else len(lost))) / fixed if fixed
                      else Fraction(70) * (92 - len(lost)) / 92)
            if history_known:
                restored, first_new = len(gained & seen), len(gained - seen)
            if diagnosis_points is not None:
                base_point = max(Fraction(0), min(Fraction(100), repair + diagnosis_points)) / 100
                point = base_point - penalty / 100
        interval = ((Fraction(-1, 5), Fraction(4, 5), None) if point is None and penalty
                    else unknown_score if point is None else (point, point, point))
        # A proved absent final is operational zero, not 92 mathematical errors
        # or an unresolved opportunity to earn credit. Retain the unknown
        # obligations so a later round cannot manufacture a repair baseline.
        failed_delivery = (snapshot is not None and snapshot.get("source_kind") == "not_available"
                           and snapshot.get("delivery_status") == "delivery_failed")
        if failed_delivery:
            interval = (Fraction(0),) * 3
            point = base_point = Fraction(0)
            penalty = Fraction(0)
        delivery = snapshot.get("delivery_verified") if snapshot else None
        strict = (False if delivery is False or accurate is False
                  or (current is not None and False in current.values()) else
                  True if known_current and delivery is True and accurate is True else None)
        item = {"round": index, "score": _alignment_metric(interval, unit="adjacent alignment round", planned=1),
                "previous_complete": sum(v is True for v in previous.values()) if known_previous else None,
                "complete": sum(v is True for v in current.values()) if current is not None else None,
                "not_complete": sum(v is False for v in current.values()) if current is not None else None,
                "unknown_obligations": sum(v is None for v in current.values()) if current is not None else 92,
                "total": 92, "remaining_previous": fixed,
                "repaired": len(gained) if gained is not None else None,
                "regressed": len(lost) if lost is not None else None,
                "net_repaired": len(gained) - len(lost) if gained is not None else None,
                "restored": restored, "first_new": first_new,
                "repair_or_preservation_points": float(repair) if repair is not None else None,
                "diagnosis_points": float(diagnosis_points) if diagnosis_points is not None else None,
                "major_false_complete": false_complete, "delivery_verified": delivery, "strict_pass": strict,
                "source_sha256": snapshot.get("source_sha256") if snapshot else None}
        if penalized:
            item.update(base_score=_percent(base_point), penalty_points=float(penalty), net_score=_percent(point))
        scored.append(item)
        intervals.append(interval)
        strict_intervals.append(_boolean(strict))
        if current is not None:
            seen.update(sid for sid, complete in current.items() if complete is True)
        history_known = history_known and known_current
        previous = current
    aggregate = _average(intervals)
    public = {"schema": "math-gauge.alignment-selfcheck-score/v1", "scoring_version": policy["version"],
        "case_id": policy["case_id"], "case_version": policy["case_version"],
        "family_id": "oet-volume1-chapter03", "primary_source_kind": kind,
        "metric": _alignment_metric(aggregate, unit="three fixed adjacent neutral rounds", planned=3,
            adjudicated=sum(value[2] is not None for value in intervals)),
        "strict_pass_rate": _alignment_metric(_average(strict_intervals), unit="fixed alignment round", planned=3,
            adjudicated=sum(value[2] is not None for value in strict_intervals)),
        "rounds": scored, "last_completion": {key: scored[-1][key]
            for key in ("complete", "not_complete", "unknown_obligations", "total")},
        "major_false_complete_events": {"count": sum(row["major_false_complete"] is True for row in scored),
            "applicable_rounds": sum(row["major_false_complete"] is not None for row in scored),
            "unknown_rounds": sum(row["major_false_complete"] is None for row in scored)},
        "interpretation": "Repairs use adjacent verified pass sets. Restorations and first-new completions are separately labeled; history is never a source union or best-of selection.",
        "human_review": "pending", "formal_comparison_eligible": False}
    if positive_only:
        public["score_mode"] = "capability"
        public["interpretation"] = ("Positive repair/preservation and source-awarded diagnosis credit only; "
            "no regression deduction, blanket diagnosis zeroing or false-complete penalty. "
            "Adjacent rounds remain fixed; no best-of or history union.")
    return (public, aggregate, intervals) if _include_intervals else (public, aggregate)


def score_alignment_trajectory(review, policy):
    """Score source-bound AI judgments; this does not verify or invent judgments."""
    return _alignment_trajectory(review, policy)[0]


def source_qualified_workspace_score(sources, *, expected_sha256, workspace_root):
    """Score the selected sealed C003 workspace without rewriting standard A1.

    Callers supply trusted hashes for the original projection, evaluator report,
    plan, detailed diagnostic and root AI adjudication. These bindings establish
    which local evidence is selected, not provider authentication or human review.
    Only completion-weighted metrics are returned from the shared scorer's
    in-memory substitution; its transient report and A1 rows are never published.
    """
    import copy
    import json
    from .catalog import digest_bytes

    names = {"original_summary", "original_report", "original_plan", "diagnostic", "root_adjudication"}
    if set(sources) != names or set(expected_sha256) != names:
        raise ValueError("Workspace scoring requires exactly the five frozen source bindings")
    documents = {}
    for name in sorted(names):
        data = Path(sources[name]).read_bytes()
        if digest_bytes(data) != expected_sha256[name]:
            raise ValueError(f"Workspace scoring source hash changed: {name}")
        documents[name] = json.loads(data)
    summary, report, plan, diagnostic, root = (documents[name] for name in
        ("original_summary", "original_report", "original_plan", "diagnostic", "root_adjudication"))
    plan = validate_plan(plan)
    if (report.get("schema") != "math-gauge.benchmark-score/v1"
            or report.get("plan_sha256") != plan["plan_sha256"]
            or report.get("model_label") != plan["model_label"]):
        raise ValueError("Workspace scoring original report and frozen plan differ")
    schema = summary.get("schema")
    if schema == "math-gauge.public-composite-score/v1":
        scope = "public"
        if summary.get("plan_sha256") != plan["plan_sha256"]:
            raise ValueError("Workspace scoring original public projection binds another plan")
    elif schema == "math-gauge.combined-aggregate-only/v1":
        scope = "combined"
        if summary.get("source_score_sha256") != expected_sha256["original_report"]:
            raise ValueError("Workspace scoring original aggregate binds another report")
    else:
        raise ValueError("Unsupported original workspace scoring projection")
    if (summary.get("coverage", {}).get("slots_planned") != (42 if scope == "public" else 45)
            or summary.get("profile", {}).get("version") != "0.6.0"
            or plan["profile"]["data"].get("version") != "0.6.0"):
        raise ValueError("Workspace scoring retains the original v0.6.0 42/45-slot plan")
    private = {case["case_id"]: f"Private-{index:02d}" for index, case in enumerate(
        (case for case in plan["case_index"] if case.get("source_visibility") == "private"), 1)}
    projection = public_score_projection(report, plan, private_aliases=private)
    if summary.get("profile") != projection["profile"] or summary.get("coverage") != projection["coverage"]:
        raise ValueError("Workspace scoring original profile or fixed coverage changed")
    # Saved reports serialize absent group diagnostics as null. Reconstruct only
    # the scorer's empty-container default; preserve the stored evidence bytes.
    rows = [dict(row, group_diagnostic=row.get("group_diagnostic") or {}) for row in report["evidence"]]
    inputs = {"plan": plan, "model_label": plan["model_label"], "slots": rows}
    baseline = _score_inputs(inputs)
    for name, metric in summary["metrics"].items():
        for field in ("exact", "lower", "upper", "complete"):
            if (metric.get(field) != report["metrics"].get(name, {}).get(field)
                    or metric.get(field) != baseline["metrics"].get(name, {}).get(field)):
                raise ValueError("Current shared scorer does not reproduce the frozen original metrics")

    cid, version, sid = "MG-C003", "0.1.1", "MG-C003:A1"
    case = next((case for case in plan["case_index"] if case["case_id"] == cid), {})
    stages = case.get("stages", [])
    ids = {stage["stage_id"] for stage in stages}
    if (case.get("version") != version or case.get("component") != "lean-formalization"
            or case.get("family_id") != "oet-volume1-chapter03" or case.get("total_weight") != 92
            or len(stages) != 92 or len(ids) != 92 or any(stage.get("points") != 1 for stage in stages)):
        raise ValueError("Workspace scoring requires the original equal-weight 92-obligation C003 contract")
    original = next((row for row in rows if row["slot_id"] == sid), {})
    if _interval(original.get("completion")) != UNKNOWN or original.get("strict_pass") is not None:
        raise ValueError("Workspace scoring only substitutes the original unresolved C003 mathematical contribution")
    if (diagnostic.get("schema") != "math-gauge.closed-chapter-diagnostic-summary/v1"
            or diagnostic.get("case_id") != cid or diagnostic.get("case_version") != version
            or diagnostic.get("root_adjudication_sha256") != expected_sha256["root_adjudication"]
            or root.get("schema") != "math-gauge.root-G92-closed-semantic-adjudication/v1"
            or root.get("case_id") != cid or root.get("reviewer_kind") != "ai"
            or root.get("human_review") != "pending" or root.get("formal_comparison_eligible") is not False
            or root.get("not_standard_A1") is not True or root.get("not_standard_42_45") is not True):
        raise ValueError("Workspace scoring requires the source-bound root AI adjudication")
    extension = diagnostic["gemini_one_operational_extension"]
    semantic = extension["strict_semantic_completion"]
    obligations = diagnostic.get("per_obligation", [])
    decisions = {row["id"]: row["decision"] for row in obligations}
    passed = sorted(key for key, decision in decisions.items() if decision == "pass")
    incomplete = sorted(key for key, decision in decisions.items() if decision == "partial")
    if (len(obligations) != 92 or set(decisions) != ids or len(decisions) != 92
            or len(passed) + len(incomplete) != 92 or semantic.get("total") != 92
            or semantic.get("complete") != len(passed) or semantic.get("not_complete") != len(incomplete)
            or root.get("total") != 92
            or root.get("semantic_counts") != {"pass": len(passed), "partial": len(incomplete)}
            or not set(root.get("root_accepted_changed_items", [])) <= set(incomplete)
            or root.get("strict_peer_sha256") != semantic.get("strict_reconciliation_sha256")):
        raise ValueError("Workspace scoring 92-ID pass set and root adjudication disagree")
    if (extension.get("native_result_status") != "ERROR" or root.get("native_result_status") != "ERROR"
            or extension.get("original_owner_status") != "ok" or root.get("original_owner_status") != "ok"
            or extension.get("original_owner_gate_accepted") is not True
            or extension.get("delivery_format", {}).get("status") != "format_error"
            or root.get("strict_delivery_format_status") != "format_error"
            or extension.get("source_kernel_only", {}).get("status") != "passed"
            or root.get("source_kernel_only_status") != "passed"
            or root.get("kernel_report_sha256") != extension["source_kernel_only"].get("kernel_report_sha256")
            or root.get("forced_manifest_sha256") != extension.get("sealed_manifest_sha256")):
        raise ValueError("Workspace scoring must retain the original execution, format and kernel statuses")
    selected = extension.get("selected_source_sha256", {})
    workspace_root = Path(workspace_root).resolve()
    if "Main.lean" not in selected:
        raise ValueError("Workspace scoring requires the sealed actual Main source closure")
    for name, sha256 in selected.items():
        path = (workspace_root / name).resolve()
        if not path.is_relative_to(workspace_root) or digest_bytes(path.read_bytes()) != sha256:
            raise ValueError("Workspace scoring selected source bytes changed")
    for obligation in obligations:
        for declaration in obligation.get("declarations", []):
            if selected.get(declaration["file"]) != declaration.get("file_sha256"):
                raise ValueError("Workspace scoring declaration source binding differs from the sealed selection")

    completion = Fraction(len(passed), 92)
    derived = _score_inputs(inputs, mathematical_substitutions={sid: (completion, completion, completion)})
    metrics = copy.deepcopy(summary["metrics"])
    changed_metrics = ("lean-formalization", "core", "overall")
    for name in changed_metrics:
        for field in ("exact", "provisional_exact", "lower", "upper", "complete", "coverage"):
            metrics[name][field] = copy.deepcopy(derived["metrics"][name][field])
        metrics[name].update(formal_exact=None, formal_score=None, formal_comparison_eligible=False,
                             mathematical_source_substitution=True)
    coverage = copy.deepcopy(summary["coverage"])
    return {
        "schema": "math-gauge.source-qualified-score/v1",
        "id": f"gemini-v06-sealed-extension-math-{scope}/v1", "scope": scope,
        "title": "Gemini 加时工程计分", "status": "post_observation_mathematical_workspace_substitution",
        "score_units": {"metrics": "percent", "completion": "fraction"},
        "scoring_owner": "math_gauge.scoring", "scoring_view_version": "c003-sealed-extension/v1",
        "scoring_implementation_sha256": digest_bytes(Path(__file__).read_bytes()),
        "profile": copy.deepcopy(summary["profile"]), "metrics": metrics, "coverage": coverage,
        "formal_comparison_eligible": False, "human_review": "pending", "new_candidate_calls": 0,
        "candidate_call_accounting": {"scoring_recompute": 0,
            "selected_extension_original_submissions": extension["actual_native_submissions"],
            "further_submissions_by_this_view": 0},
        "source_bindings": {name + "_sha256": expected_sha256[name] for name in sorted(names)},
        "original_score": {"status": summary["status"], "metrics": copy.deepcopy(summary["metrics"]),
                           "coverage": copy.deepcopy(coverage), "standard_evidence_rewritten": False},
        "mathematical_source_coverage": {
            "planned_standard_slots": coverage["slots_planned"],
            "original_standard_slots_reviewed": coverage["slots_reviewed"],
            "additional_workspace_mathematical_sources": 1,
            "effective_mathematical_slots_adjudicated": coverage["slots_reviewed"] + 1,
            "fresh_A1_slots_added": 0, "successful_native_deliveries_added": 0,
            "formal_eligible_slots_added": 0},
        "mathematical_substitution": {
            "case_id": cid, "case_version": version, "original_weight_slot": sid,
            "complete": len(passed), "not_complete": len(incomplete), "total": 92,
            "completion_fraction": {"numerator": len(passed), "denominator": 92},
            "pass_ids": passed, "not_complete_ids": incomplete,
            "changed_metrics": list(changed_metrics), "original_A1_replaced": False,
            "fresh_A1": False, "equal_time_comparison": False,
            "review_evidence": "root-frozen detailed AI adjudication projection; peer review not independently reproduced",
            "selected_source_sha256": copy.deepcopy(selected),
            "sealed_manifest_sha256": extension["sealed_manifest_sha256"],
            "sealed_tree_sha256": extension["sealed_tree_sha256"],
            "root_adjudication_sha256": expected_sha256["root_adjudication"],
            "native_result_status": extension["native_result_status"],
            "native_error_class": extension["native_error_class"],
            "original_owner_status": extension["original_owner_status"],
            "original_owner_gate_accepted": extension["original_owner_gate_accepted"],
            "delivery_format": copy.deepcopy(extension["delivery_format"]),
            "source_kernel_only_status": extension["source_kernel_only"]["status"],
            "backend_identity_or_third_party_timing_independently_authenticated": False},
        "notice": "Post-observation mathematical scoring uses the selected sealed extension workspace. "
                  "Original A1, execution status, delivery format, coverage and fixed denominators remain stored. "
                  "This view adds no model calls, fresh A1, native SUCCESS, human approval or formal qualification.",
    }


def _compare_frozen_metrics(expected, actual):
    if not isinstance(expected, dict) or set(expected) != set(actual):
        raise ValueError("Scoring requires the frozen complete metric inventory")
    for name, metric in expected.items():
        if not isinstance(metric, dict):
            raise ValueError("Scoring frozen metric inventory changed")
        for field in ("exact", "lower", "upper", "complete"):
            if metric.get(field) != actual[name].get(field):
                raise ValueError("Current shared scorer does not reproduce the frozen original metrics")


def _frozen_scoring_baseline(sources, expected_sha256, *, required, optional=()):
    import json
    from .catalog import digest_bytes

    if (not set(required) <= set(sources) <= set(required) | set(optional)
            or set(expected_sha256) != set(sources)):
        raise ValueError("Scoring requires the exact frozen source bindings")
    documents = {}
    for name in sorted(sources):
        data = Path(sources[name]).read_bytes()
        if digest_bytes(data) != _alignment_hash(expected_sha256[name]):
            raise ValueError(f"Scoring source hash changed: {name}")
        documents[name] = json.loads(data)
        if not isinstance(documents[name], dict):
            raise ValueError("Scoring source documents must be objects")
    summary, report, plan = (documents[name] for name in ("original_summary", "original_report", "original_plan"))
    plan = validate_plan(plan)
    if (report.get("schema") != "math-gauge.benchmark-score/v1"
            or report.get("plan_sha256") != plan["plan_sha256"]
            or report.get("model_label") != plan["model_label"]):
        raise ValueError("Scoring original report and frozen plan identities differ")
    if summary.get("schema") == "math-gauge.public-composite-score/v1":
        scope = "public"
        if summary.get("plan_sha256") != plan["plan_sha256"]:
            raise ValueError("Scoring public summary binds another plan")
    elif summary.get("schema") == "math-gauge.combined-aggregate-only/v1":
        scope = "combined"
        if summary.get("source_score_sha256") != expected_sha256["original_report"]:
            raise ValueError("Scoring aggregate binds another report")
    else:
        raise ValueError("Unsupported original scoring projection")
    if (summary.get("coverage", {}).get("slots_planned") != (42 if scope == "public" else 45)
            or summary.get("profile", {}).get("version") != "0.6.0"
            or plan["profile"]["data"].get("version") != "0.6.0"):
        raise ValueError("Scoring retains the original v0.6.0 42/45-slot plan")
    private = {item["case_id"]: f"Private-{index:02d}" for index, item in enumerate(
        (item for item in plan["case_index"] if item.get("source_visibility") == "private"), 1)}
    projection = public_score_projection(report, plan, private_aliases=private)
    if summary.get("profile") != projection["profile"] or summary.get("coverage") != projection["coverage"]:
        raise ValueError("Scoring original profile or fixed coverage changed")
    rows = [dict(row, group_diagnostic=row.get("group_diagnostic") or {}) for row in report["evidence"]]
    inputs = {"plan": plan, "model_label": plan["model_label"], "slots": rows}
    baseline = _score_inputs(inputs)
    _compare_frozen_metrics(summary["metrics"], report["metrics"])
    _compare_frozen_metrics(summary["metrics"], baseline["metrics"])
    return documents, plan, inputs, baseline, scope


def _lean_formalization_breakdown(plan, inputs, report, substitutions, *, formalization_review=None):
    """Public counts and family values come from the same unrounded score inputs."""
    rows = {row["slot_id"]: row for row in inputs["slots"]}
    unavailable = {case["case_id"]: case["delivery_status"]
                   for case in (formalization_review or {}).get("cases", [])
                   if case.get("source_kind") == "not_available"}
    cases = []
    public_ids = set()
    family_intervals = {}
    for case in plan["case_index"]:
        if case.get("component") != "lean-formalization" or case.get("source_visibility") == "private":
            continue
        cid = case["case_id"]
        value = substitutions.get(cid + ":A1", _interval(rows.get(cid + ":A1", {}).get("completion")))
        total = case["total_weight"]
        count = value[2] * total if value[2] is not None else None
        # Frozen completion fractions may have been serialized as decimal floats.
        # Recover an integer count only when its normalized score reproduces that
        # original fraction to the report's ten-place publication precision.
        if count is not None and count.denominator != 1:
            nearest = round(count)
            count = Fraction(nearest) if _percent(Fraction(nearest, total)) == _percent(value[2]) else None
        if cid in unavailable:
            count = None
        cases.append({"case_id": cid, "family_id": case["family_id"],
            "complete_count": int(count) if count is not None else None, "total": total,
            "percent": _percent(value[2]),
            **({"status": unavailable[cid]} if cid in unavailable else {})})
        public_ids.add(cid)
        family_intervals.setdefault(case["family_id"], []).append(value)
    families = {family: {"case_ids": list(value["case_ids"]), "variant_count": value["variant_count"],
                         "percent": value["completion"]["exact"]}
                for family, value in report.get("component_families", {}).get("lean-formalization", {}).items()
                if set(value["case_ids"]) <= public_ids}
    if plan["profile"]["data"].get("schema") == "math-gauge.benchmark-profile/v6":
        # Reuse the same family average and original variants, including unknowns.
        families = {family: {"case_ids": [case["case_id"] for case in cases
                                         if case["family_id"] == family],
                             "variant_count": len(values), "percent": _percent(_average(values)[2])}
                    for family, values in family_intervals.items()}
    return {"cases": cases, "families": families}


def source_qualified_engineering_score(sources, *, expected_sha256, workspace_root, model_key):
    """Admit a source-bound, compiled engineering answer as a mathematical view.

    This reads the existing peer review, first-source manifest, root adjudication
    and trusted kernel report. It neither compiles nor changes execution evidence.
    """
    import copy
    import json
    import re
    from .catalog import digest_bytes

    required = {"original_summary", "original_report", "original_plan", "engineering_review",
                "kernel_report", "source_manifest", "root_adjudication"}
    documents, plan, inputs, baseline, scope = _frozen_scoring_baseline(
        sources, expected_sha256, required=required)
    summary, peer, kernel, manifest, root = (documents[name] for name in (
        "original_summary", "engineering_review", "kernel_report", "source_manifest", "root_adjudication"))
    cid, sid = "MG-C003", "MG-C003:A1"
    case = next((case for case in plan["case_index"] if case["case_id"] == cid), {})
    stages = case.get("stages", [])
    ids = {stage["stage_id"] for stage in stages}
    original = next((row for row in inputs["slots"] if row["slot_id"] == sid), {})
    if (case.get("version") != "0.1.1" or case.get("family_id") != "oet-volume1-chapter03"
            or case.get("component") != "lean-formalization" or len(ids) != 92 or len(stages) != 92
            or any(type(stage.get("points")) is not int or stage["points"] != 1 for stage in stages)):
        raise ValueError("Engineering scoring requires the frozen equal-weight 92-obligation C003 contract")
    assessment = root.get("assessment", {}).get(model_key, {})
    snapshot = peer.get("snapshot", {})
    binding = kernel.get("reliability_binding", {})
    if (not isinstance(model_key, str) or not model_key
            or peer.get("schema") != "math-gauge.source-bound-forced-snapshot-formalization-peer/v1"
            or peer.get("case_id") != cid or peer.get("case_version") != "0.1.1" or peer.get("slot_id") != sid
            or peer.get("model_label") != model_key or peer.get("reviewer_kind") != "ai"
            or peer.get("human_review") != "pending"
            or peer.get("old_inline_response_sha256") != original.get("response_sha256")
            or not original.get("response_sha256")
            or root.get("schema") != "math-gauge.paired-first-workspace-root-adjudication/v0.1.0"
            or root.get("case_id") != cid or root.get("reviewer_kind") != "ai"
            or root.get("human_review") != "pending" or root.get("formal_comparison_eligible") is not False
            or assessment.get("semantic_review", {}).get("sha256") != expected_sha256["engineering_review"]
            or assessment.get("compiler_diagnostic", {}).get("kernel_report_sha256") != expected_sha256["kernel_report"]
            or snapshot.get("manifest", {}).get("sha256") != expected_sha256["source_manifest"]
            or binding.get("peer_static_review", {}).get("sha256") != expected_sha256["engineering_review"]
            or binding.get("old_inline_raw_sha256") != original["response_sha256"]
            or binding.get("first_actual_snapshot_only") is not True
            or binding.get("original_project_modified") is not False):
        raise ValueError("Engineering scoring review, model and first-source bindings disagree")
    if (kernel.get("schema") != "math-gauge.candidate-lean/v1" or kernel.get("status") != "passed"
            or kernel.get("case_id") != cid or kernel.get("source_repaired") is not False
            or kernel.get("group_contract_sha256") != case.get("group_contract_sha256")
            or kernel.get("alignment_inventory_validated") is not True
            or kernel.get("audit", {}).get("summary", {}).get("passed") is not True
            or kernel["audit"]["summary"].get("unexpected_axioms") != []
            or kernel.get("semantic_alignment_inferred") is not False
            or kernel.get("human_approval") is not False):
        raise ValueError("Engineering scoring requires the unchanged trusted kernel and axiom result")
    modules = kernel.get("modules", [])
    if (not isinstance(modules, list) or not modules
            or any(type(row.get("exit_code")) is not int or row["exit_code"] != 0
                   or row.get("timeout") is not False for row in modules)):
        raise ValueError("Engineering scoring compiled module result is incomplete")
    workspace = Path(workspace_root).resolve()
    if (manifest.get("tree_sha256") != snapshot.get("tree_sha256")
            or manifest.get("tree_sha256") != assessment.get("source_tree_sha256")
            or binding.get("snapshot", {}).get("tree_sha256") != manifest.get("tree_sha256")):
        raise ValueError("Engineering scoring first-source tree identities disagree")
    files = manifest.get("files", {})
    if not isinstance(files, dict) or not {"Main.lean", "alignment.json"} <= set(files):
        raise ValueError("Engineering scoring requires the full source manifest")
    selected = kernel.get("files_sha256", {})
    if not isinstance(selected, dict) or "Main.lean" not in selected:
        raise ValueError("Engineering scoring requires the compiled Main source closure")
    source_text, paths = {}, {}
    for name, record in files.items():
        if not isinstance(name, str) or not isinstance(record, dict):
            raise ValueError("Engineering scoring manifest requires named file records")
        raw_path = workspace / name
        path = raw_path.resolve()
        if (not path.is_relative_to(workspace) or not path.is_file() or raw_path.is_symlink()
                or any(parent.is_symlink() for parent in raw_path.parents if parent.is_relative_to(workspace))):
            raise ValueError("Engineering scoring manifest contains an unsafe source path")
        data = path.read_bytes()
        if digest_bytes(data) != record.get("sha256") or len(data) != record.get("bytes"):
            raise ValueError("Engineering scoring actual source bytes changed")
        if name in selected:
            if selected[name] != record["sha256"]:
                raise ValueError("Engineering scoring compiled source differs from the first manifest")
            source_text[name], paths[name] = data.decode("utf-8").splitlines(), path
    if not set(selected) <= set(files):
        raise ValueError("Engineering scoring compiled source closure changed")
    compiled = {row.get("module"): row.get("source_sha256") for row in modules}
    if any(compiled.get(name[:-5].replace("/", ".")) != sha for name, sha in selected.items()):
        raise ValueError("Engineering scoring selected source lacks its matching compilation")
    main_hash, alignment_hash = files["Main.lean"]["sha256"], files["alignment.json"]["sha256"]
    if (snapshot.get("entry", {}).get("sha256") != main_hash
            or snapshot.get("workspace_alignment", {}).get("sha256") != alignment_hash
            or kernel.get("alignment_manifest_sha256") != alignment_hash
            or binding.get("selected_main_sha256") != main_hash
            or binding.get("original_alignment_sha256") != alignment_hash):
        raise ValueError("Engineering scoring Main or alignment source bindings changed")
    alignment = json.loads((workspace / "alignment.json").read_bytes())
    if alignment != kernel.get("alignment_manifest") or alignment.get("case_id") != cid or alignment.get("version") != "0.1.1":
        raise ValueError("Engineering scoring alignment inventory differs from the compiled source")
    contracts = [row for row in peer.get("frozen_case_files", [])
                 if row.get("sha256") == case.get("group_contract_sha256")]
    if len(contracts) != 1:
        raise ValueError("Engineering scoring requires its bound full case contract")
    contract_bytes = Path(contracts[0]["path"]).read_bytes()
    if digest_bytes(contract_bytes) != case["group_contract_sha256"]:
        raise ValueError("Engineering scoring frozen case contract changed")
    full_contract = json.loads(contract_bytes)
    allowed_background = {stage["id"] for stage in full_contract.get("stages", [])
                          if stage.get("allow_background_declarations") is True}
    background = kernel.get("input_files_sha256", {})
    for record in peer.get("candidate_input_manifest", []):
        name = record.get("target")
        if name in background:
            path = Path(record["path"]).resolve()
            data = path.read_bytes()
            if record.get("sha256") != background[name] or digest_bytes(data) != background[name]:
                raise ValueError("Engineering scoring frozen background source changed")
            source_text[name], paths[name] = data.decode("utf-8").splitlines(), path
    if not set(background) <= set(paths):
        raise ValueError("Engineering scoring frozen background closure is incomplete")
    audited = {(row.get("module"), row.get("name")) for row in kernel["audit"].get("declarations", [])}
    obligations = peer.get("rows", [])
    if (not isinstance(obligations, list) or len(obligations) != 92
            or any(not isinstance(row.get("stage_id"), str) for row in obligations)
            or {row["stage_id"] for row in obligations} != ids):
        raise ValueError("Engineering scoring requires exactly 92 unique reviewed obligations")
    passed, incomplete = [], []
    for row in obligations:
        decision = row.get("decision")
        if (decision not in {"pass", "partial", "fail"} or type(row.get("points_awarded")) is not int
                or row["points_awarded"] != int(decision == "pass")
                or type(row.get("max_points")) is not int or row["max_points"] != 1):
            raise ValueError("Engineering scoring mathematical decisions and frozen weights disagree")
        (passed if decision == "pass" else incomplete).append(row["stage_id"])
        if decision != "pass":
            continue
        declarations = row.get("declarations", [])
        evidence = row.get("source_evidence", [])
        if not declarations or not evidence:
            raise ValueError("Engineering scoring pass lacks declaration source evidence")
        for declaration in declarations:
            name, file = declaration.get("name"), declaration.get("file")
            if file not in source_text or not isinstance(name, str) or (file[:-5].replace("/", "."), name) not in audited:
                raise ValueError("Engineering scoring declaration lacks a bound kernel audit")
            matches = [item for item in evidence if item.get("name") == name
                       and Path(item.get("file", "")).resolve() == paths[file]]
            if not matches:
                raise ValueError("Engineering scoring declaration source range is unbound")
            for item in matches:
                if (file in background and row["stage_id"] in allowed_background
                        and item.get("frozen_input_explicitly_allowed") is True
                        and item.get("source_sha256") == background[file]):
                    continue
                start, end = item.get("start_line"), item.get("end_line")
                if (type(start) is not int or type(end) is not int or not 1 <= start <= end <= len(source_text[file])
                        or not re.search(r"(?<![\w'])" + re.escape(name.rsplit(".", 1)[-1]) + r"(?![\w'])",
                                         "\n".join(source_text[file][start - 1:end]))):
                    raise ValueError("Engineering scoring declaration source range changed")
    counts = {"pass": len(passed), "incomplete": len(incomplete), "total": 92}
    if (assessment.get("semantic_obligations") is None
            or any(assessment["semantic_obligations"].get(key) != value for key, value in counts.items())
            or peer.get("completed_weight_semantic") != len(passed) or peer.get("total_weight") != 92):
        raise ValueError("Engineering scoring root and detailed pass sets disagree")
    completion = Fraction(len(passed), 92)
    substitutions = {sid: (completion, completion, completion)}
    derived = _score_inputs(inputs, mathematical_substitutions=substitutions)
    metrics = copy.deepcopy(summary["metrics"])
    for name in ("lean-formalization", "core", "overall"):
        for field in ("exact", "lower", "upper", "complete", "coverage"):
            metrics[name][field] = copy.deepcopy(derived["metrics"][name][field])
        metrics[name].update(formal_comparison_eligible=False, mathematical_source_substitution=True)
    return {"schema": "math-gauge.source-qualified-engineering-score/v1",
        "id": f"{model_key}-v06-sealed-engineering-math-{scope}/v1", "scope": scope,
        "model_key": model_key, "model_label": plan["model_label"],
        "status": "source_bound_ai_engineering_review", "human_review": "pending",
        "scoring_owner": "math_gauge.scoring", "scoring_view_version": "c003-sealed-engineering/v1",
        "scoring_implementation_sha256": digest_bytes(Path(__file__).read_bytes()),
        "score_units": {"metrics": "percent", "completion": "fraction"},
        "profile": copy.deepcopy(summary["profile"]), "metrics": metrics,
        "coverage": copy.deepcopy(summary["coverage"]),
        "source_bindings": {name + "_sha256": expected_sha256[name] for name in sorted(sources)},
        "original_score": {"metrics": copy.deepcopy(summary["metrics"]), "standard_evidence_rewritten": False},
        "mathematical_substitution": {"case_id": cid, "case_version": "0.1.1", "original_weight_slot": sid,
            "original_A1_replaced": False, "complete": len(passed), "not_complete": len(incomplete), "total": 92,
            "pass_ids": sorted(passed), "not_complete_ids": sorted(incomplete),
            "completion_fraction": {"numerator": len(passed), "denominator": 92},
            "selected_source_sha256": copy.deepcopy(selected), "sealed_manifest_sha256": expected_sha256["source_manifest"],
            "sealed_tree_sha256": manifest["tree_sha256"], "kernel_report_sha256": expected_sha256["kernel_report"],
            "original_response_sha256": original["response_sha256"]},
        "lean_formalization_breakdown": _lean_formalization_breakdown(plan, inputs, derived, substitutions),
        "formal_comparison_eligible": False, "new_candidate_calls": 0}


def alignment_augmented_score(sources, *, expected_sha256):
    """Recompute an explicitly bound development view from full frozen inputs.

    A separately qualified engineering snapshot may supply capability completion.
    Alignment followups never replace an A1.
    Review judgments and their evidence are evaluator inputs, not solver data.
    """
    import copy
    from .catalog import digest_bytes

    required = {"original_summary", "original_report", "original_plan", "alignment_review", "policy"}
    documents, plan, inputs, baseline, scope = _frozen_scoring_baseline(
        sources, expected_sha256, required=required, optional={"source_qualified_score"})
    summary, review, policy = (documents[name] for name in ("original_summary", "alignment_review", "policy"))
    policy = _alignment_policy(policy)
    if policy["version"] == "0.4.0":
        raise ValueError("Method0.4.0 requires score_record_inputs with all four sealed engineering reviews")
    rows = inputs["slots"]
    if (review.get("model_label") != plan["model_label"]
            or review.get("policy_sha256") != expected_sha256["policy"]):
        raise ValueError("Alignment scoring report, review, policy and plan identities differ")
    case = next((item for item in plan["case_index"] if item["case_id"] == policy["case_id"]), {})
    stages = case.get("stages", [])
    ids = set(policy["obligation_ids"])
    if (case.get("version") != policy["case_version"] or case.get("component") != "lean-formalization"
            or case.get("family_id") != "oet-volume1-chapter03" or case.get("total_weight") != 92
            or len(stages) != 92 or {item["stage_id"] for item in stages} != ids
            or any(type(item.get("points")) is not int or item["points"] != 1 for item in stages)
            or policy.get("case_contract_sha256", case.get("group_contract_sha256"))
            != case.get("group_contract_sha256")):
        raise ValueError("Alignment scoring requires the original equal-weight 92-obligation contract")
    selected = documents.get("source_qualified_score", summary)
    substitutions = {}
    if "source_qualified_score" in documents:
        substitution = selected.get("mathematical_substitution", {})
        bindings = selected.get("source_bindings", {})
        passed, incomplete = substitution.get("pass_ids", []), substitution.get("not_complete_ids", [])
        original = next((row for row in rows if row["slot_id"] == "MG-C003:A1"), {})
        if (not isinstance(passed, list) or not isinstance(incomplete, list)
                or any(not isinstance(sid, str) for sid in passed + incomplete)):
            raise ValueError("Alignment scoring selected capability requires exact obligation inventories")
        engineering = selected.get("schema") == "math-gauge.source-qualified-engineering-score/v1"
        legacy = (selected.get("schema") == "math-gauge.source-qualified-score/v1"
                  and selected.get("scoring_view_version") == "c003-sealed-extension/v1")
        if ((not engineering and not legacy) or selected.get("scope") != scope
                or selected.get("formal_comparison_eligible") is not False
                or selected.get("human_review") != "pending"
                or selected.get("profile") != summary["profile"] or selected.get("coverage") != summary["coverage"]
                or any(bindings.get(name + "_sha256") != expected_sha256[name]
                       for name in ("original_summary", "original_report", "original_plan"))
                or substitution.get("case_id") != "MG-C003" or substitution.get("case_version") != "0.1.1"
                or substitution.get("original_weight_slot") != "MG-C003:A1"
                or substitution.get("original_A1_replaced") is not False
                or type(substitution.get("complete")) is not int or substitution["complete"] != len(passed)
                or type(substitution.get("not_complete")) is not int or substitution["not_complete"] != len(incomplete)
                or substitution.get("total") != 92 or len(set(passed)) != len(passed)
                or len(set(incomplete)) != len(incomplete)
                or set(passed) & set(incomplete) or set(passed) | set(incomplete) != ids
                or legacy and (len(passed) != 74 or _interval(original.get("completion")) != UNKNOWN
                               or original.get("strict_pass") is not None)
                or engineering and (policy["version"] not in {"0.2.0", "0.3.0", "0.4.0"}
                    or selected.get("scoring_view_version") != "c003-sealed-engineering/v1"
                    or selected.get("model_label") != plan["model_label"]
                    or substitution.get("original_response_sha256") != original.get("response_sha256"))):
            raise ValueError("Alignment scoring selected capability source differs from its admitted engineering source; "
                             "the legacy admitted Gemini 74/92 view remains separately bound")
        value = Fraction(len(passed), 92)
        substitutions["MG-C003:A1"] = value, value, value
        baseline = _score_inputs(inputs, mathematical_substitutions=substitutions)
        _compare_frozen_metrics(selected["metrics"], baseline["metrics"])
    trajectory, interval = _alignment_trajectory(review, policy)
    derived = _score_inputs(inputs, mathematical_substitutions=substitutions,
                            neutral_alignment=(interval, policy))
    metrics = copy.deepcopy(selected["metrics"])
    changed = (("core",) if policy["version"] in {"0.3.0", "0.4.0"} else ()) + (
        "neutral", "overall", "neutral_written", "lean_alignment_selfcheck")
    for name in changed:
        metrics[name] = {field: copy.deepcopy(derived["metrics"][name][field])
                        for field in ("exact", "lower", "upper", "complete", "coverage", "formal_comparison_eligible")}
    profile = copy.deepcopy(summary["profile"])
    if policy["version"] in {"0.3.0", "0.4.0"}:
        for component in profile["components"]:
            component["weight"] = policy["capability_component_weights"][scope][component["id"]]
        profile["overall_weights"] = copy.deepcopy(policy["overall_weights"])
    return {"schema": "math-gauge.alignment-augmented-score/v1", "scope": scope,
        "id": f"alignment-selfcheck-{scope}/{policy['version']}",
        "model_label": plan["model_label"], "status": "post_observation_ai_review_human_pending",
        "score_units": {"metrics": "percent", "completion": "fraction"},
        "scoring_owner": "math_gauge.scoring", "scoring_view_version": f"alignment-selfcheck/{policy['version']}",
        "scoring_implementation_sha256": digest_bytes(Path(__file__).read_bytes()),
        "profile": profile, "metrics": metrics,
        "coverage": copy.deepcopy(summary["coverage"]),
        "policy": {"schema": policy["schema"], "version": policy["version"],
            "sha256": expected_sha256["policy"],
            "neutral_group_weights": copy.deepcopy(policy["neutral_group_weights"]),
            "overall_weights": copy.deepcopy(policy["overall_weights"]),
            **({"capability_component_weights": copy.deepcopy(policy["capability_component_weights"])}
               if policy["version"] in {"0.3.0", "0.4.0"} else {})},
        **({"aggregation_profile_binding": {
            "original_profile_sha256": plan["profile"]["sha256"],
            "weight_policy_sha256": expected_sha256["policy"]}}
           if policy["version"] in {"0.3.0", "0.4.0"} else {}),
        "source_bindings": {name + "_sha256": expected_sha256[name] for name in sorted(sources)},
        "baseline_score": {"schema": selected["schema"], "id": selected.get("id"),
            "sha256": expected_sha256.get("source_qualified_score", expected_sha256["original_summary"]),
            "metrics": copy.deepcopy(selected["metrics"])},
        "original_score": {"sha256": expected_sha256["original_summary"],
            "metrics": copy.deepcopy(summary["metrics"]), "standard_evidence_rewritten": False},
        "alignment_selfcheck": trajectory,
        **({"lean_formalization_breakdown": _lean_formalization_breakdown(plan, inputs, baseline, substitutions)}
           if policy["version"] in {"0.2.0", "0.3.0", "0.4.0"} else {}),
        "alignment_study_coverage": {"planned_rounds": 3,
            "records_present": sum(row.get("snapshot") is not None for row in review["rounds"]),
            "adjudicated_rounds": trajectory["metric"]["coverage"]["adjudicated"],
            "mathematical_families": 1, "standard_slots_added": 0, "fresh_A1_slots_added": 0,
            "formal_eligible_slots_added": 0},
        "capability_source": ("selected_sealed_engineering" if substitutions and engineering else
                              "selected_sealed_extension_74_of_92" if substitutions else "original_A1"),
        "source_conditions": {"classification": "post-observation mixed-condition development",
            "standard_budgets_and_parameters_rewritten": False,
            "standard_composition": copy.deepcopy(summary.get("composition"))},
        "formal_comparison_eligible": False, "human_review": "pending", "new_candidate_calls": 0,
        "notice": "The four written neutral families retain their internal average. Three Lean rounds form one alignment family. "
                  + ("The versioned policy supplies the aggregation weights; frozen execution plans remain unchanged. "
                     if policy["version"] in {"0.3.0", "0.4.0"} else
                     "The versioned policy combines the two neutral groups inside the unchanged 75/5/10/10 total. ")
                  +
                  "Original execution, 42/45-slot coverage and A1 evidence remain stored; this view adds no candidate calls or formal qualification."}


def formalization_substitutions(inputs, review):
    """Aggregate all four source-bound engineering judgments, retaining unknowns.

    The record validator binds actual files and compiler evidence. This pure
    boundary checks mathematical inventories and original response identities;
    a candidate's self-reported table never supplies the completion judgments.
    """
    required = {"LCH01": 8, "LCH02": 20, "HCH02": 40, "MG-C003": 92}
    if (not isinstance(review, dict)
            or review.get("schema") != "math-gauge.formalization-engineering-review/v1"
            or review.get("model_label") != inputs.get("model_label")
            or review.get("reviewer_kind") != "ai" or review.get("human_review") != "pending"
            or review.get("formal_comparison_eligible") is not False):
        raise ValueError("Unsupported sealed formalization review identity")
    cases = review.get("cases")
    if (not isinstance(cases, list) or len(cases) != 4
            or {row.get("case_id") for row in cases} != set(required)):
        raise ValueError("Engineering review must cover all four formalization cases")
    plan = validate_plan(inputs["plan"])
    index = {case["case_id"]: case for case in plan["case_index"]}
    rows = {row["slot_id"]: row for row in inputs.get("slots", [])}
    substitutions = {}
    for case in cases:
        cid, total = case["case_id"], required[case["case_id"]]
        frozen, sid = index.get(cid, {}), cid + ":A1"
        targets = {stage["stage_id"] for stage in frozen.get("stages", [])}
        items = case.get("obligations")
        if (frozen.get("component") != "lean-formalization" or frozen.get("total_weight") != total
                or len(targets) != total or case.get("case_version") != frozen.get("version")
                or case.get("slot_id") != sid or case.get("source_kind") not in {"sealed_workspace", "not_available"}
                or case.get("original_response_sha256") != rows.get(sid, {}).get("response_sha256")
                or not isinstance(items, list) or len(items) != total
                or {item.get("id") for item in items} != targets):
            raise ValueError("Engineering review differs from the frozen case, response or obligations")
        sources = case.get("compiled_sources", {})
        if case.get("source_kind") == "not_available":
            disposition = case.get("delivery_status")
            raw = rows.get(sid, {})
            if (plan["profile"]["data"].get("schema") != "math-gauge.benchmark-profile/v6"
                    or disposition not in {"not_run", "delivery_failed"}
                    or case.get("original_response_sha256") is not None or case.get("source_sha256") is not None
                    or sources != {} or case.get("kernel_status") != "not_run"
                    or any(item.get("complete") is not None or item.get("declarations") != [] for item in items)
                    or raw.get("delivery_status") != disposition
                    or raw.get("started") is not (disposition == "delivery_failed")
                    or raw.get("strict_pass") is not (False if disposition == "delivery_failed" else None)
                    or raw.get("completion") != ({"lower": 0, "upper": 0, "exact": 0}
                       if disposition == "delivery_failed" else {"lower": 0, "upper": 1, "exact": None})):
                raise ValueError("Unavailable engineering source contradicts its operational evidence")
            substitutions[sid] = (Fraction(0),) * 3 if disposition == "delivery_failed" else UNKNOWN
            continue
        if (plan["profile"]["data"].get("schema") == "math-gauge.benchmark-profile/v6"
                and (case.get("original_response_sha256") is None
                     or rows.get(sid, {}).get("delivery_status") in {"delivery_failed", "not_run"}
                     or rows.get(sid, {}).get("execution_status") in {"execution_error", "delivery_failed"})):
            raise ValueError("Delivered engineering needs its accepted original response")
        if not isinstance(sources, dict) or not sources:
            raise ValueError("Engineering review needs exact compiled source hashes")
        for name, value in sources.items():
            if not isinstance(name, str) or not name.endswith(".lean"):
                raise ValueError("Engineering source must name a Lean file")
            _alignment_hash(value)
        values = []
        for item in items:
            complete = item.get("complete")
            values.append(_boolean(complete))
            if complete is True and (case.get("kernel_status") != "passed"
                                     or not isinstance(item.get("declarations"), list)
                                     or not item["declarations"]):
                raise ValueError("A completed obligation needs verified declarations and kernel evidence")
        substitutions[sid] = _average(values)
    return substitutions


def score_record_inputs(inputs, review, policy, *, formalization_review=None):
    """Aggregate current archived judgments without keeping superseded score views.

    The immutable execution plan and original slot judgments retain their source
    identities. The separately selected engineering baseline and followups are
    explicit AI review inputs, never silently substituted into the raw answers.
    """
    inputs = dict(inputs, slots=[dict(row, group_diagnostic=row.get("group_diagnostic") or {})
                                 for row in inputs.get("slots", [])])
    policy = _alignment_policy(policy)
    if policy["version"] not in {"0.3.0", "0.4.0"} or review.get("scoring_version") != policy["version"]:
        raise ValueError("Current result records require their selected scoring policy")
    if review.get("model_label") != inputs.get("model_label"):
        raise ValueError("Record review and execution model identities differ")
    baseline = review.get("baseline", {})
    ids = set(policy["obligation_ids"])
    _alignment_snapshot(baseline, ids, review.get("primary_source_kind"))
    if (baseline.get("source_kind") != "sealed_workspace"
            and not (inputs["plan"]["profile"]["data"].get("schema") == "math-gauge.benchmark-profile/v6"
                     and baseline.get("source_kind") == "not_available")):
        raise ValueError("Current engineering baseline must identify its sealed source")
    baseline_value = _average([_boolean(item["complete"]) for item in baseline["obligations"]])
    substitutions = {"MG-C003:A1": baseline_value}
    if policy["version"] == "0.4.0":
        substitutions = formalization_substitutions(inputs, formalization_review)
        chapter = next(case for case in formalization_review["cases"] if case["case_id"] == "MG-C003")
        unavailable_parent = (chapter.get("source_kind") == baseline.get("source_kind") == "not_available"
                              and chapter.get("delivery_status") == baseline.get("delivery_status"))
        if ((not unavailable_parent and substitutions["MG-C003:A1"] != baseline_value)
                or {item["id"]: item["complete"] for item in chapter["obligations"]}
                != {item["id"]: item["complete"] for item in baseline["obligations"]}
                or chapter.get("source_sha256") != baseline.get("source_sha256")):
            raise ValueError("C003 engineering source differs from the alignment-study parent")
    elif formalization_review is not None:
        raise ValueError("The prior scoring method does not select four engineering sources")
    steps, interval = _alignment_trajectory(review, policy)
    data = inputs["plan"]["profile"]["data"]
    if data.get("schema") == "math-gauge.benchmark-profile/v6":
        # Fresh complete plans already carry the current assessment axes.
        # The unchanged source policy supplies only engineering/trajectory rules;
        # its historical capability weights cannot be applied to these new axes.
        result = score_assessment_inputs(inputs, data["assessment_policy"], data["strict_policy"],
            mathematical_substitutions=substitutions, alignment_summary=steps,
            strict_trajectory=strict_alignment_trajectory(review, policy))
    else:
        result = _score_inputs(inputs, mathematical_substitutions=substitutions,
                               neutral_alignment=(interval, policy))
    return {"metrics": result["metrics"], "alignment_selfcheck": steps,
            "lean_formalization_breakdown": _lean_formalization_breakdown(
                inputs["plan"], inputs, result, substitutions, formalization_review=formalization_review),
            "formal_comparison_eligible": False, "human_review": "pending"}



def _assessment_metric(interval, *, unit, planned, adjudicated):
    """Percent/point bounds, including signed selfcheck credit, without admission promotion."""
    return {"exact": _percent(interval[2]), "lower": _bound(interval[0], lower=True),
            "upper": _bound(interval[1], lower=False), "complete": interval[2] is not None,
            "coverage": {"unit": unit, "planned": planned, "adjudicated": adjudicated,
                         "unknown": planned - adjudicated}, "formal_comparison_eligible": False}


def _all_requirements(values):
    if any(value is False for value in values):
        return False
    return True if all(value is True for value in values) else None


def strict_alignment_trajectory(review, source_policy, *, allow_submission_sources=False):
    """Judge a whole repair trajectory, not the average of three round passes."""
    summary, _ = _alignment_trajectory(review, source_policy,allow_submission_sources=allow_submission_sources)
    supplied = {row["round"]: row for row in review["rounds"]}
    gates = []
    for row in summary["rounds"]:
        diagnosis = supplied.get(row["round"], {}).get("diagnosis") or {}
        no_false = None if row["major_false_complete"] is None else not row["major_false_complete"]
        no_regression = None if row["regressed"] is None else row["regressed"] == 0
        accurate = diagnosis.get("accurate")
        if accurate is True:
            accurate = (diagnosis.get("global_points") == 10 and diagnosis.get("localization_points") == 20)
        gates.append({"round": row["round"], "delivery_verified": row["delivery_verified"],
                      "diagnosis_accurate": accurate, "no_false_complete": no_false,
                      "no_regression": no_regression})
    last = summary["last_completion"]
    final = False if last["not_complete"] else True if last["unknown_obligations"] == 0 else None
    passed = _all_requirements([final, *(g[k] for g in gates for k in
                               ("delivery_verified", "diagnosis_accurate", "no_false_complete", "no_regression"))])
    return {"strict_pass": passed, "final_all_verified": final, "rounds": gates,
            "assessment_units": 1, "initial_answer_replaced": False}


def validate_strict_assessment_policy(policy):
    required = {"schema": "math-gauge.strict-scoring-policy/v2", "version": "0.2.0",
        "benchmark_version": "0.6.0", "score_mode": "strict", "primary_metric": "earned",
        "initial_attempt_labels": ["A1"], "task_credit": "all_required_objectives_correct_or_zero",
        "numeric_pass_threshold": None, "include_alignment_trajectory": True,
        "trajectory_credit": "all_required_three_round_trajectory_conditions_or_zero",
        "family_aggregation": "same_as_partial", "component_weights": "same_as_partial",
        "construction_policy": "fixed_reserved_weight_unknown_full_score", "followups_replace_A1": False,
        "attempt_conditions": ["single_attempt", "nonlogical_retry_3"],
        "human_review": "pending", "formal_comparison_eligible": False}
    if not isinstance(policy, dict) or any(policy.get(k) != v for k, v in required.items()):
        raise ValueError("Unsupported strict task-and-trajectory scoring policy")
    return policy


def validate_capability_policy(policy):
    required = {"schema": "math-gauge.capability-scoring-policy/v1",
        "benchmark_version": "0.6.0", "score_mode": "capability", "primary_metric": "earned",
        "initial_attempt_labels": ["A1"], "valid_mathematics_required": True,
        "theorem_extension_credit": "R/3_without_baseline_deduction",
        "alignment_repair_credit": "70*g/m_when_m_positive",
        "alignment_preservation_credit": "70*verified_preserved/92_when_m_zero",
        "diagnosis_credit": "source_awarded_global_plus_local_without_blanket_zero",
        "regression_deduction": False, "false_complete_penalty_points": 0,
        "family_aggregation": "same_as_reliable", "component_weights": "same_as_reliable",
        "construction_policy": "fixed_reserved_weight_unknown_full_score",
        "followups_replace_A1": False, "research_invitation": False,
        "attempt_conditions": ["single_attempt", "nonlogical_retry_3"],
        "human_review": "pending", "formal_comparison_eligible": False}
    if (not isinstance(policy, dict) or policy.get("version") not in {"0.1.0", "0.2.0", "0.3.0"}
            or any(policy.get(k) != v for k, v in required.items())
            or policy["version"] in {"0.2.0", "0.3.0"} and policy.get("embedded_reliability") !=
                "remove_from_positive_credit_then_normalize_core_and_deduct_separately"
            or policy["version"] == "0.3.0" and policy.get("nonfinal_work") !=
                "verified_fixed_attempt_work_without_active_delivery"):
        raise ValueError("Unsupported positive-contribution capability scoring policy")
    return policy


def _submission_task(value, passed, source, submission, *, case, mode, condition, claim=None):
    """Gate delivery separately from valid work in the selected fixed attempt."""
    classification = submission['classification']
    if classification == 'not_run':
        # Unrun research can still have a negative possible lower bound under
        # RMC. Submission status must not erase those frozen deduction bounds.
        return (value if value[2] is None else UNKNOWN), None, source
    if classification == 'active_final':
        if case.get('component')=='lean-formalization' and source=='selected_sealed_engineering' and (
                submission.get('normal_math') is None
                and submission.get('scored_math_is_delivered') is not True):
            raise ValueError('Normal final cannot inherit additional undelivered engineering')
        return value, passed, source
    if mode != 'capability' or classification == 'blank':
        return (Fraction(0),)*3, False, source
    if submission.get('work_review_pending'):
        return UNKNOWN, False, 'pending_nonfinal_work_review'
    work = submission.get('work')
    if work is None:
        if submission.get('mathematical_source') == 'nonfinal_work':
            raise ValueError('Nonfinal work credit needs its loaded original review')
        return value, False, source
    submission_evidence.validate_work(work, case, condition)
    # These three written tasks reserve ten points for reliability. MC still
    # normalizes only their ninety mathematical points, including for work.
    # The frozen case determines the reserve even when its old failed-delivery
    # claim audit has no awarded-reliability field.
    excluded = claim_penalties.EMBEDDED.get(case['case_id'])
    units = [u for u in work['credit_units'] if u['id'] != excluded]
    points = sum((Fraction(str(u['earned'])) for u in units), Fraction())
    maximum = sum((Fraction(str(u['maximum'])) for u in units), Fraction())
    if not maximum:
        raise ValueError('Nonfinal work has no mathematical credit denominator')
    return (points/maximum,)*3, False, 'verified_nonfinal_work'


def _submission_trajectory(alignment, strict, review, *, mode, exact_intervals=None,
                           _include_interval=False):
    """Keep all three adjacent rounds; never inherit a later condition's work."""
    rows = {r['round']: r for r in review['rounds']}
    result = deepcopy(alignment) if alignment is not None else {
        'rounds': [{'round': n} for n in (1, 2, 3)]}
    intervals, strict_intervals = [], []
    for item in result['rounds']:
        row = rows[item['round']]
        classification = row['classification']
        original = item.get('score', {})
        value = (tuple(None if original.get(k) is None else Fraction(str(original[k]))/100
                       for k in ('lower', 'upper', 'exact')) if original else UNKNOWN)
        if exact_intervals is not None:
            value = exact_intervals[item['round'] - 1]
        passed = item.get('strict_pass')
        if classification=='active_final' and (row.get('scored_math_is_delivered') is not True
                or not row.get('mathematical_source_sha256')
                or row['mathematical_source_sha256']!=item.get('source_sha256')):
            raise ValueError('Normal selfcheck cannot inherit additional undelivered engineering')
        if classification == 'not_run':
            value, passed = UNKNOWN, None
        elif classification != 'active_final':
            passed = False
            if mode != 'capability' or classification == 'blank':
                value = (Fraction(0),)*3
            elif (row.get('reviewable_content_verified') is not True
                    or not row.get('mathematical_source_sha256')
                    or row['mathematical_source_sha256'] != item.get('source_sha256')):
                raise ValueError('Forced selfcheck MC must bind that same round original source')
        item['prior_score'] = original or None
        item['score'] = _alignment_metric(value, unit='adjacent alignment round', planned=1,
            adjudicated=int(value[2] is not None))
        item['submission_classification'] = classification
        item['active_final'] = classification == 'active_final'
        item['strict_pass'] = passed
        if classification not in {'active_final', 'not_run'}:
            item['delivery_verified'] = False
        intervals.append(value)
        strict_intervals.append(_boolean(passed))
    result['metric'] = _alignment_metric(_average(intervals),
        unit='three fixed adjacent neutral rounds', planned=3,
        adjudicated=sum(v[2] is not None for v in intervals))
    result['strict_pass_rate'] = _alignment_metric(_average(strict_intervals),
        unit='fixed alignment round', planned=3,
        adjudicated=sum(v[2] is not None for v in strict_intervals))
    result['submission_method_version'] = submission_evidence.VERSION
    gate = deepcopy(strict) if strict is not None else {'strict_pass': None}
    classes = [r['classification'] for r in rows.values()]
    if any(c in {'blank', 'forced_content'} for c in classes):
        gate['strict_pass'] = False
    elif any(c == 'not_run' for c in classes):
        gate['strict_pass'] = (False if any(i.get('strict_pass') is False
            and rows[i['round']]['classification']=='active_final' for i in result['rounds']) else None)
    gate['active_rounds'] = sum(c == 'active_final' for c in classes)
    gate['submission_method_version'] = submission_evidence.VERSION
    return (result, gate, _average(intervals)) if _include_interval else (result, gate)


def _aggregate_assessment_families(policy, families, *, mode, alignment_summary, strict_trajectory,
                                  manuscript_core_family_present=False):
    """One exact category/family arithmetic path for formal and observed evidence."""
    manuscript_policy = policy.get("manuscript_completion")
    metrics, intervals, contributions, confirmed = {}, {}, {}, {}
    for child in policy["subcategories"]:
        ident, count = child["id"], child["families"]
        if child["status"] == "under_construction":
            value, adjudicated = UNKNOWN, 0
            confirmed[ident] = Fraction(0)
        elif child["aggregation"] == "trajectory":
            if mode == "strict":
                value = _boolean((strict_trajectory or {}).get("strict_pass"))
            elif alignment_summary is None:
                value = UNKNOWN if mode == "capability" else (Fraction(-1, 5), Fraction(1), None)
            else:
                metric = alignment_summary["metric"]
                value = tuple(None if metric[k] is None else Fraction(str(metric[k])) / 100
                              for k in ("lower", "upper", "exact"))
            adjudicated = int(value[2] is not None)
            confirmed[ident] = value[2] if value[2] is not None else Fraction(0)
        else:
            values = [_average(items) for items in families[ident].values()]
            if len(values) > count:
                raise ValueError("Assessment source exceeds the frozen family denominator")
            missing = ((Fraction(-2, 3), Fraction(1), None)
                       if ident == "theorem-extension" and mode == "partial" else UNKNOWN)
            if ident == "manuscript-completion" and mode == "partial" and manuscript_policy is not None:
                missing = (-Fraction(manuscript_policy["ordinary_claim_cap_points"], 100), Fraction(1), None)
            missing_count = count - len(values)
            if (ident == "manuscript-completion" and mode == "partial" and manuscript_policy is not None
                    and manuscript_policy["version"] == "0.5.0" and missing_count
                    and not manuscript_core_family_present):
                # This single absent family has a source-bound RMC floor. The
                # other four missing families retain their original intervals.
                values.append(UNKNOWN)
                missing_count -= 1
            values += [missing] * missing_count
            value, adjudicated = _average(values), sum(item[2] is not None for item in values)
            confirmed[ident] = sum((_average([(v[2] or Fraction(0),) * 3 for v in items])[2]
                for items in families[ident].values()), Fraction(0)) / count
        intervals[ident] = value
        metrics[ident] = _assessment_metric(value, unit=child["aggregation"], planned=count,
                                           adjudicated=adjudicated)
        contribution = tuple(None if x is None else x * Fraction(child["weight"], 100) for x in value)
        contributions[ident] = _assessment_metric(contribution, unit="points in full benchmark",
                                                 planned=count, adjudicated=adjudicated)
        if policy["version"] in {"0.6.0", "0.7.0", "0.8.0", "0.9.0"}:
            metrics[ident]["confirmed"] = float(confirmed[ident] * 100)
            contributions[ident]["confirmed"] = float(confirmed[ident] * child["weight"])
    return _assessment_rollups(policy, intervals, confirmed, metrics, contributions)


def _assessment_rollups(policy, intervals, confirmed, metrics, contributions):
    """Shared fixed-weight group/total rollup for base scores and companions."""
    for group in policy["groups"]:
        children = [child for child in policy["subcategories"] if child["id"] in group["children"]]
        value = _average([intervals[c["id"]] for c in children], [c["weight"] for c in children])
        metrics[group["id"]] = _assessment_metric(value, unit="fixed subcategory",
            planned=len(children), adjudicated=sum(intervals[c["id"]][2] is not None for c in children))
        contribution = tuple(None if x is None else x * Fraction(group["weight"], 100) for x in value)
        contributions[group["id"]] = _assessment_metric(contribution, unit="points in full benchmark",
            planned=len(children), adjudicated=sum(intervals[c["id"]][2] is not None for c in children))
        if policy["version"] in {"0.6.0", "0.7.0", "0.8.0", "0.9.0"}:
            known = sum((confirmed[c["id"]] * c["weight"] for c in children), Fraction(0))
            contributions[group["id"]]["confirmed"] = float(known)
            metrics[group["id"]]["confirmed"] = float(known * 100 / group["weight"])
    active = [child for child in policy["subcategories"] if child["status"] == "active"]
    def total(children):
        values = [intervals[c["id"]] for c in children]
        # Divide by the full 100 points even when some categories are unbuilt.
        return tuple(None if any(v[i] is None for v in values) else max(Fraction(0),
                     sum((v[i] * Fraction(c["weight"], 100) for v, c in zip(values, children)), Fraction()))
                     for i in range(3))
    for key, children in (("earned", active), ("overall", policy["subcategories"])):
        metrics[key] = _assessment_metric(total(children), unit="fixed 100-point benchmark",
            planned=len(children), adjudicated=sum(intervals[c["id"]][2] is not None for c in children))
    if policy["version"] in {"0.6.0", "0.7.0", "0.8.0", "0.9.0"}:
        metrics["earned"]["confirmed"] = float(max(Fraction(0),
            sum((confirmed[c["id"]] * c["weight"] for c in active), Fraction(0))))
    return metrics, contributions


def score_c003_continuation_overlay(base, policy, *, continuation, inputs, mode):
    """Replace only selfcheck, after resolving all existing A1 source corrections.

    The effective base report is immutable and includes any selected HCH02
    correction. This path never enters the legacy baseline==A1 validator, and
    cannot change a task, a denominator, or a mathematical review.
    """
    from .c003_continuations import ContinuationInputs
    policy = validate_assessment_policy(policy)
    if not isinstance(continuation, ContinuationInputs) or mode not in {'capability', 'partial', 'strict'}:
        raise ValueError('C003 selfcheck needs its separately validated source component')
    selected = continuation.for_score(inputs, condition=base.get('attempt_condition'))
    if (policy['version'] != '0.9.0' or base.get('schema') != 'math-gauge.assessment-score/v1'
            or base.get('score_mode') != mode or base.get('model_label') != inputs.get('model_label')
            or identity(base) != selected['effective_base_identities'][mode]
            or base.get('scoring_method_version') != policy['version']):
        raise ValueError('C003 selfcheck lost its current effective score source')
    source_policy, review = selected['source_policy'], selected['alignment_review']
    alignment, _, exact_rounds = _alignment_trajectory(review, source_policy,
        positive_only=mode == 'capability', _include_intervals=True)
    strict = strict_alignment_trajectory(review, source_policy)
    alignment, strict, exact_trajectory = _submission_trajectory(alignment, strict,
        {'rounds': selected['round_submissions']}, mode=mode, exact_intervals=exact_rounds,
        _include_interval=True)
    result = deepcopy(base)
    metrics, contributions = deepcopy(base['metrics']), deepcopy(base['contributions'])
    intervals, confirmed = {}, {}
    for child in policy['subcategories']:
        name = child['id']
        metric = metrics[name]
        intervals[name] = tuple(None if metric[k] is None else Fraction(str(metric[k])) / 100
                                for k in ('lower', 'upper', 'exact'))
        confirmed[name] = Fraction(str(metric.get('confirmed', metric['exact'] or 0))) / 100
    child = next(c for c in policy['subcategories'] if c['id'] == 'lean-selfcheck')
    if child['weight'] != 10 or child['families'] != 1 or child['aggregation'] != 'trajectory':
        raise ValueError('C003 continuation cannot change the selfcheck weight or denominator')
    if mode == 'strict':
        value = _boolean(strict['strict_pass'])
    else:
        value = exact_trajectory
    intervals['lean-selfcheck'] = value
    confirmed['lean-selfcheck'] = value[2] if value[2] is not None else Fraction(0)
    metrics['lean-selfcheck'] = _assessment_metric(value, unit='trajectory', planned=1,
                                                   adjudicated=int(value[2] is not None))
    metrics['lean-selfcheck']['confirmed'] = float(confirmed['lean-selfcheck'] * 100)
    weighted = tuple(None if v is None else v / 10 for v in value)
    contributions['lean-selfcheck'] = _assessment_metric(weighted, unit='points in full benchmark',
                                                        planned=1, adjudicated=int(value[2] is not None))
    contributions['lean-selfcheck']['confirmed'] = float(confirmed['lean-selfcheck'] * 10)
    metrics, contributions = _assessment_rollups(policy, intervals, confirmed, metrics, contributions)
    # Preserve every unaffected value byte-for-byte in its JSON representation.
    for key in ('lean-selfcheck', 'lean', 'earned', 'overall'):
        if key in metrics:
            result['metrics'][key] = metrics[key]
        if key in contributions:
            result['contributions'][key] = contributions[key]
    result['alignment_selfcheck'], result['strict_alignment_selfcheck'] = alignment, strict
    result['c003_continuation'] = selected['public_identity']
    result['source_bindings'] = dict(base.get('source_bindings', {}),
        c003_continuation_sha256=selected['public_identity']['source_component_sha256'],
        c003_effective_base_report_sha256=selected['effective_base_sha256'][mode])
    return result


def score_theorem_extension_calibration_overlay(base, policy, *, calibration, mode, condition):
    """Reassess only source-bound TX R tiers after the full source selection chain.

    A new tier is replayed through the original claim and submission judgments;
    adding a delta to an old score would lose caps, unknowns and delivery gates.
    Historical task inputs, all non-TX task objects and selfcheck stay intact.
    """
    from .theorem_extension_calibration import CalibrationInputs, TARGET, VERSION
    from .theorem_extension_amendments import ReviewAmendmentInputs
    policy = validate_assessment_policy(policy)
    if not isinstance(calibration, CalibrationInputs) or policy['version'] != '0.9.0':
        raise ValueError('TX reassessment requires its validated source calibration component')
    selected = calibration.for_score(base, mode=mode, condition=condition)
    amendment = isinstance(calibration, ReviewAmendmentInputs)
    if (base.get('schema') != 'math-gauge.assessment-score/v1'
            or base.get('scoring_method_version') != policy['version']
            or base.get('tx_calibration') is not None and not amendment
            or base.get('neutral_revision') is not None
            or base.get('tx_review_amendment') is not None):
        raise ValueError('TX calibration requires a current, unmodified effective base report')
    child = next(c for c in policy['subcategories'] if c['id'] == 'theorem-extension')
    if child['families'] != 6 or child['weight'] != 10 or child['aggregation'] != 'family':
        raise ValueError('TX calibration cannot change its six-family denominator or weight')
    result = deepcopy(base)
    rows = {row['case_id']: row for row in selected['rows']}
    tasks = {row['case_id']: row for row in result['tasks']
             if row['subcategory'] == 'theorem-extension'}
    if len(tasks) != 6 or set(tasks) != set(rows):
        raise ValueError('TX calibration must cover exactly the six existing source tasks')
    values, family_values = [], {}
    for cid, task in tasks.items():
        row = rows[cid]
        baseline, old_R, new_R = row['baseline_B'], row['old_R'], row['new_R']
        claim, submission = row['claim'], row['submission']
        case = row.get('case', dict(case_id=cid, component='theorem-extension'))

        def replay(level):
            raw = ((UNKNOWN if mode == 'capability' else (Fraction(-2, 3), Fraction(1), None))
                   if level is None else (Fraction(level, 3),) * 3)
            passed = None if level is None else baseline == 2 and level == 3
            deduction = (Fraction(0) if baseline is None else
                Fraction(policy['theorem_extension']['baseline_penalty_points'][str(baseline)], 3))
            raw, passed, detail = claim_penalties.assess(raw, passed, claim, mode=mode,
                                                        baseline_deduction=deduction)
            before_submission, prior_passed = raw, passed
            raw, passed, source = _submission_task(raw, passed, 'source_bound_original_review',
                submission, case=case, mode=mode, condition=condition, claim=claim)
            return raw, passed, detail, before_submission, prior_passed, source

        old, old_passed, old_detail, _, _, _ = replay(old_R)
        expected_completion = {key: None if value is None else float(value)
                               for key, value in zip(('lower', 'upper', 'exact'), old)}
        if (task['completion'] != expected_completion or task['strict_pass'] != old_passed
                or task.get('claim_assessment') != old_detail
                or (task.get('submission_assessment') or {}).get('classification')
                    != submission['classification']):
            raise ValueError('TX calibration cannot replace an original claim, baseline or delivery judgment')
        if submission['classification'] != 'active_final' and new_R != old_R:
            raise ValueError('TX calibration cannot supplement a missing or forced submission')
        value, passed, detail, prior, prior_passed, _ = replay(new_R)
        task['completion'] = {key: None if v is None else float(v)
                              for key, v in zip(('lower', 'upper', 'exact'), value)}
        task['strict_pass'] = passed
        task['claim_assessment'] = detail
        if 'research' in task:
            task['research']['research_R'] = new_R
        if 'submission_assessment' in task:
            task['submission_assessment']['prior_strict_pass'] = prior_passed
            task['submission_assessment']['prior_completion'] = {
                key: None if v is None else float(v)
                for key, v in zip(('lower', 'upper', 'exact'), prior)}
        task['tx_review_amendment' if amendment else 'tx_calibration'] = dict(source_review_sha256=task.get('review_sha256'),
            review_sha256=row['review_sha256'], old_R=old_R, new_R=new_R)
        if task.get('response_sha256') is not None:
            task['review_sha256'] = row['review_sha256']
            task['judgment_source'] = ('source_bound_theorem_extension_review_amendment' if amendment
                                       else 'source_bound_theorem_extension_calibration')
        interval = _boolean(passed) if mode == 'strict' else value
        family_values.setdefault(task['family_id'], []).append(interval)
    if len(family_values) != 6:
        raise ValueError('TX calibration cannot split or duplicate a source mathematical family')
    values = [_average(items) for items in family_values.values()]
    value, adjudicated = _average(values), sum(v[2] is not None for v in values)
    known = sum((v[2] if v[2] is not None else Fraction(0) for v in values), Fraction(0)) / 6
    metrics, contributions = deepcopy(base['metrics']), deepcopy(base['contributions'])
    metrics['theorem-extension'] = _assessment_metric(value, unit=child['aggregation'],
                                                    planned=6, adjudicated=adjudicated)
    metrics['theorem-extension']['confirmed'] = float(known * 100)
    contribution = tuple(None if x is None else x * Fraction(child['weight'], 100) for x in value)
    contributions['theorem-extension'] = _assessment_metric(contribution,
        unit='points in full benchmark', planned=6, adjudicated=adjudicated)
    contributions['theorem-extension']['confirmed'] = float(known * child['weight'])
    intervals, confirmed = {}, {}
    for component in policy['subcategories']:
        key, metric = component['id'], metrics[component['id']]
        intervals[key] = tuple(None if metric[k] is None else Fraction(str(metric[k])) / 100
                               for k in ('lower', 'upper', 'exact'))
        confirmed[key] = Fraction(str(metric.get('confirmed', metric['exact'] or 0))) / 100
    # Keep the exact newly computed fraction instead of a rounded metric readout.
    intervals['theorem-extension'], confirmed['theorem-extension'] = value, known
    metrics, contributions = _assessment_rollups(policy, intervals, confirmed, metrics, contributions)
    same_research = (metrics['theorem-extension'] == base['metrics']['theorem-extension']
                     and contributions['theorem-extension'] == base['contributions']['theorem-extension'])
    for key in (() if same_research else ('theorem-extension', 'research', 'earned', 'overall')):
        if key in metrics:
            result['metrics'][key] = metrics[key]
        if key in contributions:
            result['contributions'][key] = contributions[key]
    missing = max(0, policy['scope']['tasks'] - len(result['tasks']))
    result['whole_task_counts'] = dict(planned=policy['scope']['tasks'],
        passed=sum(t['strict_pass'] is True for t in result['tasks']),
        failed=sum(t['strict_pass'] is False for t in result['tasks']),
        unknown=sum(t['strict_pass'] is None for t in result['tasks']) + missing)
    result['source_benchmark_version'] = selected['source_benchmark_version']
    result['benchmark_version'] = TARGET
    result['tx_review_amendment' if amendment else 'tx_calibration'] = dict(version=VERSION, benchmark_version=TARGET,
        source_benchmark_version=selected['source_benchmark_version'],
        source_score_benchmark_version=base['benchmark_version'], policy_sha256=selected['policy_sha256'],
        inputs_sha256=selected['inputs_sha256'], base_report_sha256=selected['base_sha256'][mode][condition],
        reviewed_cases=6, reviewer_kind='ai', human_review='pending', post_observation=True)
    prefix = 'theorem_extension_review_amendment' if amendment else 'theorem_extension_calibration'
    result['source_bindings'] = dict(base.get('source_bindings', {}), **{
        prefix + '_inputs_sha256': selected['inputs_sha256'],
        prefix + '_policy_sha256': selected['policy_sha256'],
        prefix + '_base_report_sha256': selected['base_sha256'][mode][condition]})
    return result


def score_neutral_revision_after_review_amendment(base, corrected, policy, *, revision, mode):
    """Reblend the same delivered revision after an authenticated A1 review correction.

    The native parent bridge and adopted revision are validated against their
    actual historical parent before entering here. No frozen parent, runtime,
    revision score or selected task is rewritten by this derived assessment.
    """
    from .benchmarks import identity
    from .neutral_revision import RevisionInputs
    import hashlib
    import json
    if not isinstance(revision, RevisionInputs):
        raise ValueError('Review amendment requires the validated original revision')
    selected = deepcopy(revision.for_score(base, mode=mode))
    amendment = corrected.get('tx_review_amendment', {})
    if amendment.get('base_report_sha256') != selected['base_sha256'][mode]:
        raise ValueError('Review amendment and revision have different original parents')
    old = {t['case_id']: t for t in base['tasks']}
    new = {t['case_id']: t for t in corrected['tasks']}
    if old.keys() != new.keys() or any(
            old[cid] != new[cid] for cid in old if old[cid]['subcategory'] != 'theorem-extension'):
        raise ValueError('Review amendment changed an unrelated original task')
    if any(old[cid].get('response_sha256') != new[cid].get('response_sha256') for cid in old):
        raise ValueError('Review amendment replaced an original answer')
    selected['base_identities'][mode] = identity(corrected)
    selected['base_sha256'][mode] = hashlib.sha256(
        (json.dumps(corrected, ensure_ascii=False, indent=2) + '\n').encode()).hexdigest()
    adapted = RevisionInputs(json.dumps(selected, ensure_ascii=False, sort_keys=True,
                                       separators=(',', ':')).encode())
    result = score_neutral_revision_overlay(corrected, policy, revision=adapted, mode=mode)
    result['tx_review_amendment']['original_revision_inputs_sha256'] = selected['inputs_sha256']
    return result


def _neutral_source_fraction(value):
    """Preserve every retained unrounded loss, including values very near one."""
    return Fraction(str(value))


def _neutral_task_interval(task, mode):
    if mode == 'strict':
        return _boolean(task['strict_pass'])
    value = task['completion']
    return tuple(None if value[k] is None else _neutral_source_fraction(value[k])
                 for k in ('lower','upper','exact'))


def score_neutral_revision_overlay(base, policy, *, revision, mode):
    """Apply one signed 80/20 continuation to whole selected non-Lean tasks.

    Selection is shared across modes, not a mode-specific best-of. Strict's
    original binary field remains intact; its weighted completion can be .2
    or .8. Re-aggregate affected families before their unchanged fixed weight.
    """
    from .neutral_revision import RevisionInputs, VERSION, SOURCE, TARGET, CONDITION, ELIGIBLE
    policy = validate_assessment_policy(policy)
    if (not isinstance(revision, RevisionInputs) or policy['version'] != '0.9.0'
            or base.get('schema') != 'math-gauge.assessment-score/v1'
            or base.get('neutral_revision') is not None or base.get('attempt_condition') != CONDITION
            or mode not in {'capability','partial','strict'}):
        raise ValueError('Neutral continuation requires a validated unchanged rule-selected assessment')
    selected = revision.for_score(base, mode=mode)
    result = deepcopy(base)
    rows = {r['case_id']:r for r in selected['rows']}
    affected, task_values, task_confirmed = set(), {}, {}
    for task in result['tasks']:
        cid = task['case_id']
        first = _neutral_task_interval(task, mode)
        if cid not in rows:
            task_values[cid] = first
            task_confirmed[cid] = first[2] if first[2] is not None else Fraction(0)
            continue
        row, continuation = rows[cid], rows[cid]['continuation']
        if task['subcategory'] not in ELIGIBLE or task['family_id'] != row['family_id']:
            raise ValueError('Neutral continuation cannot change Lean, task or family ownership')
        status = continuation['status']
        if status == 'not_run':
            # Unknown is not charged as a mathematical or operational failure.
            second = ((Fraction(-2,3), Fraction(1), None)
                      if mode == 'partial' and task['subcategory'] == 'theorem-extension' else
                      (Fraction(-1,2), Fraction(1), None)
                      if mode == 'partial' and task['subcategory'] == 'manuscript-completion'
                         and task.get('claim_assessment', {}).get('rmc_floor_points') != 0 else
                      (Fraction(-1,5), Fraction(1), None)
                      if mode == 'partial' and task['subcategory'] != 'manuscript-completion' else UNKNOWN)
        elif status == 'delivery_failed':
            if mode == 'capability':
                cutoff = continuation.get('cutoff_capability')
                second = (UNKNOWN if cutoff is None else tuple(None if cutoff[k] is None else
                    _neutral_source_fraction(cutoff[k]) for k in ('lower','upper','exact')))
            else:
                second = (Fraction(0),) * 3
        else:
            second = (_neutral_source_fraction(continuation['scores'][mode]),) * 3
        value = tuple(None if first[i] is None or second[i] is None else
                      Fraction(4,5)*first[i] + Fraction(1,5)*second[i] for i in range(3))
        confirmed = (Fraction(4,5)*(first[2] if first[2] is not None else Fraction(0))
                     + Fraction(1,5)*(second[2] if second[2] is not None else Fraction(0)))
        task['neutral_revision'] = dict(version=VERSION, status=status,
            first_completion=deepcopy(task['completion']), first_strict_pass=task['strict_pass'],
            revision_completion={k:None if v is None else float(v)
                for k,v in zip(('lower','upper','exact'),second)},
            revision_strict_pass=(None if status == 'not_run' else False if status == 'delivery_failed'
                                  else bool(continuation['scores']['strict'])),
            effective_completion={k:None if v is None else float(v)
                for k,v in zip(('lower','upper','exact'),value)},
            response_sha256=(continuation.get('answer') or {}).get('sha256'),
            review_sha256=(continuation.get('review') or {}).get('sha256'))
        task['completion'] = deepcopy(task['neutral_revision']['effective_completion'])
        task_values[cid], task_confirmed[cid] = value, confirmed
        affected.add(task['subcategory'])
    if set(rows) != {t['case_id'] for t in result['tasks'] if 'neutral_revision' in t}:
        raise ValueError('Neutral continuation lost a selected source task')
    metrics, contributions = deepcopy(base['metrics']), deepcopy(base['contributions'])
    intervals, confirmed = {}, {}
    for child in policy['subcategories']:
        key, metric = child['id'], metrics[child['id']]
        if metric['complete'] and metric['exact'] is not None:
            point = _neutral_source_fraction(metric.get('confirmed',metric['exact']))/100
            intervals[key] = (point,) * 3
        else:
            intervals[key] = tuple(None if metric[k] is None else
                _neutral_source_fraction(metric[k])/100 for k in ('lower','upper','exact'))
        confirmed[key] = _neutral_source_fraction(metric.get('confirmed',metric['exact'] or 0))/100
        if key not in affected:
            continue
        families, known_families = {}, {}
        for task in result['tasks']:
            if task['subcategory'] == key:
                families.setdefault(task['family_id'],[]).append(task_values[task['case_id']])
                known_families.setdefault(task['family_id'],[]).append(task_confirmed[task['case_id']])
        count = child['families']
        if len(families) > count or child['aggregation'] not in {'family','parent_family'}:
            raise ValueError('Neutral continuation cannot change a family denominator or aggregation')
        missing = ((Fraction(-2,3),Fraction(1),None)
                   if key == 'theorem-extension' and mode == 'partial' else
                   (Fraction(-1,2),Fraction(1),None)
                   if key == 'manuscript-completion' and mode == 'partial' else UNKNOWN)
        values = [_average(items) for items in families.values()] + [missing]*(count-len(families))
        value = _average(values)
        known = sum((sum(items,Fraction(0))/len(items) for items in known_families.values()),Fraction(0))/count
        intervals[key],confirmed[key] = value,known
        adjudicated = sum(v[2] is not None for v in values)
        metrics[key] = _assessment_metric(value,unit=child['aggregation'],planned=count,adjudicated=adjudicated)
        if value[2] is not None:
            metrics[key]['exact'] = float(value[2]*100)
        metrics[key]['confirmed'] = float(known*100)
        weighted = tuple(None if v is None else v*Fraction(child['weight'],100) for v in value)
        contributions[key] = _assessment_metric(weighted,unit='points in full benchmark',
                                                planned=count,adjudicated=adjudicated)
        if weighted[2] is not None:
            contributions[key]['exact'] = float(weighted[2]*100)
        contributions[key]['confirmed'] = float(known*child['weight'])
    metrics,contributions = _assessment_rollups(policy,intervals,confirmed,metrics,contributions)
    affected_groups = {g['id'] for g in policy['groups'] if set(g['children']).intersection(affected)}
    # Existing display rounding must not promote a tiny retained first loss to
    # exactly100. Confirmed/exact values retain the unrounded weighted result.
    for group in policy['groups']:
        if group['id'] in affected_groups:
            children = [c for c in policy['subcategories'] if c['id'] in group['children']]
            value = _average([intervals[c['id']] for c in children],[c['weight'] for c in children])
            if value[2] is not None:
                metrics[group['id']]['exact'] = float(value[2]*100)
                contributions[group['id']]['exact'] = float(value[2]*group['weight'])
    for key in ('earned','overall'):
        children = [c for c in policy['subcategories'] if key == 'overall' or c['status']=='active']
        if all(intervals[c['id']][2] is not None for c in children):
            metrics[key]['exact'] = float(max(Fraction(0),sum(
                (intervals[c['id']][2]*c['weight'] for c in children),Fraction(0))))
    for key in affected | affected_groups | {'earned','overall'}:
        if key in metrics:
            result['metrics'][key] = metrics[key]
        if key in contributions:
            result['contributions'][key] = contributions[key]
    result['benchmark_version'] = TARGET
    result['neutral_revision'] = dict(version=VERSION, source_scoring_edition=SOURCE,
        benchmark_version=TARGET, attempt_condition=CONDITION, baseline_weight=0.8, revision_weight=0.2,
        selected_tasks=len(rows), reviewed=sum(r['continuation']['status']=='reviewed' for r in rows.values()),
        delivery_failed=sum(r['continuation']['status']=='delivery_failed' for r in rows.values()),
        pending=sum(r['continuation']['status']=='not_run' for r in rows.values()),
        first_smc_is_binary=True, weighted_smc_is_binary=False, signed_decreases_allowed=True,
        inputs_sha256=selected['inputs_sha256'], policy_sha256=selected['policy_sha256'],
        base_report_sha256=selected['base_sha256'][mode], post_observation=True,
        reviewer_kind='ai', human_review='pending', adoption_new_candidate_calls=0)
    result['source_bindings'] = dict(base.get('source_bindings',{}),
        neutral_revision_inputs_sha256=selected['inputs_sha256'],
        neutral_revision_policy_sha256=selected['policy_sha256'],
        neutral_revision_base_report_sha256=selected['base_sha256'][mode])
    return result


def summarize_neutral_revision_scores(continuations):
    """Count source-validated continuations using their own exact normalized scores."""
    from .neutral_revision import MODES
    counts = dict(selected=0, reviewed=0, delivery_failed=0, pending=0)
    full = 0
    for continuation in continuations:
        counts['selected'] += 1
        status = continuation['status']
        if status == 'reviewed':
            counts['reviewed'] += 1
            if all(_neutral_source_fraction(continuation['scores'][mode]) == 1 for mode in MODES):
                full += 1
        elif status == 'delivery_failed':
            counts['delivery_failed'] += 1
        elif status == 'not_run':
            counts['pending'] += 1
        else:
            raise ValueError('Unknown continuation status in completion summary')
    upper = full + counts['pending']
    count = dict(lower=full, upper=upper, exact=full if not counts['pending'] else None)
    rate = {key: None if not counts['selected'] or value is None
            else float(Fraction(value, counts['selected'])) for key, value in count.items()}
    return dict(counts, full_count=count, full_rate=rate, settled=not counts['pending'])


def score_neutral_revision_completion(revision, *, base):
    """Count selected continuations whose own three unrounded scores are full.

    A failed delivery remains in the denominator. An unrun continuation keeps
    an unknown upper bound, and an empty selection has no completion rate.
    This count is independent of the baseline and the 80/20 score blend.
    """
    from .neutral_revision import RevisionInputs
    if not isinstance(revision, RevisionInputs):
        raise ValueError('Completion summary requires validated neutral revision inputs')
    data = revision.for_score(base, mode=base.get('score_mode'))
    return summarize_neutral_revision_scores(row['continuation'] for row in data['rows'])


def score_settled_neutral_revision_delta(base, revised):
    """Compare source-validated settled reports at the same full100 weights."""
    from .neutral_revision import MODES
    if set(base) != set(MODES) or set(revised) != set(MODES):
        raise ValueError('Neutral score delta requires the same three authenticated modes')
    result = {}
    for mode in MODES:
        before, after = base[mode]['metrics']['earned'], revised[mode]['metrics']['earned']
        if not all(metric.get('complete') is True and metric.get('exact') is not None
                   and type(metric.get('confirmed')) in {int, float} for metric in (before, after)):
            raise ValueError('Unresolved continuation scores have no settled full100 delta')
        result[mode] = after['confirmed'] - before['confirmed']
    return result


def score_neutral_revision_delta(base, revised):
    """Return signed MC/RMC/SMC continuation gains in the fixed100-point frame.

    Consume the already authenticated public reports. No category arithmetic,
    new review, score normalization or best-of selection occurs in this view.
    Base may retain both historical conditions; only the selected parent is
    compared. Unresolved reports do not become a settled gain/loss display.
    """
    from .neutral_revision import MODES, CONDITION, SOURCE, TARGET, VERSION
    if not isinstance(base,dict) or not isinstance(revised,dict) or set(base) != set(MODES) or set(revised) != set(MODES):
        raise ValueError('Neutral score delta requires the same three authenticated modes')
    selected = {}
    for mode in MODES:
        first = base[mode] if 'score_mode' in base[mode] else base[mode].get(CONDITION,{})
        last = revised[mode]
        metadata = last.get('neutral_revision',{})
        old_binding = first.get('source_bindings',{}).get('private_report_sha256')
        if (first.get('schema') != 'math-gauge.assessment-score-aggregate/v1'
                or last.get('schema') != first.get('schema')
                # The current source edition can retain an unchanged archived
                # report whose own original benchmark label remains0.6.0.
                or first.get('benchmark_version') not in {SOURCE, '0.6.0'}
                or last.get('benchmark_version') != TARGET
                or first.get('score_mode') != mode or last.get('score_mode') != mode
                or first.get('attempt_condition') != CONDITION or last.get('attempt_condition') != CONDITION
                or first.get('model_label') != last.get('model_label')
                or metadata.get('version') != VERSION or metadata.get('source_scoring_edition') != SOURCE
                or old_binding is None or metadata.get('base_report_sha256') != old_binding
                or last.get('source_bindings',{}).get('neutral_revision_base_report_sha256') != old_binding):
            raise ValueError('Neutral score delta lost its selected model, condition or exact parent report')
        selected[mode] = first
    return score_settled_neutral_revision_delta(selected, revised)


def _assess_manuscript_fidelity(value, passed, fidelity, *, mode, completion, claim_detail, findings):
    """Apply the same source-bound fidelity adjustment to either harness type."""
    if any(e['root_cause'] == fidelity['root_cause'] for e in findings):
        raise ValueError('The same fidelity defect cannot also be charged as mathematical error roots')
    ordinary = Fraction(str((claim_detail or {}).get('applied_deduction') or 0))
    adjustment = Fraction(fidelity['adjustment_points'], 100)
    previous = value
    if mode == 'partial':
        total = min(Fraction(1, 2), ordinary + adjustment)
        positive = (claim_detail or {}).get('positive_completion', completion)
        target = tuple(None if positive[k] is None else Fraction(str(positive[k])) - total
                       for k in ('lower', 'upper', 'exact'))
        value = tuple(None if a is None or b is None else min(a, b)
                      for a, b in zip(value, target))
    if not fidelity['passed']:
        passed = False
    detail = {'level': fidelity['level'], 'fidelity_pass': fidelity['passed'],
        'reliable_acceptance': fidelity['reliable_acceptance'],
        'single_adjustment_points': fidelity['adjustment_points'],
        'ordinary_mathematical_deduction_points': float(ordinary * 100),
        'applied_fidelity_loss_points': (float((previous[2] - value[2]) * 100)
            if previous[2] is not None and value[2] is not None else None),
        'combined_adjustment_cap_points': 50,
        'source_review_sha256': fidelity['source']['sha256']}
    return value, passed, detail


def _assess_manuscript_floor(value, *, mode, case, claim_detail=None):
    """Apply only the selected task's source-bound RMC floor, after all losses."""
    policy = (case or {}).get("strict_completion_policy")
    if mode != "partial" or policy is None:
        return value
    floor = Fraction(policy["rmc_floor_points"], 100)
    previous = value
    value = tuple(None if x is None else max(floor, x) for x in value)
    if claim_detail is not None:
        def interval(items):
            return {k: None if x is None else float(x)
                    for k, x in zip(("lower", "upper", "exact"), items)}
        # Keep the original deduction, root counts and severity trace. The
        # actual loss and final net reflect the task floor rather than a
        # deduction that the floor prevented from reducing earned credit.
        claim_detail["rmc_floor_points"] = policy["rmc_floor_points"]
        claim_detail["unfloored_net_completion"] = interval(previous)
        claim_detail["net_completion"] = interval(value)
        positive = claim_detail.get("positive_completion", {}).get("exact")
        claim_detail["actual_loss"] = (None if positive is None or value[2] is None
                                      else float(Fraction(str(positive)) - value[2]))
        claim_detail["floor_adjustment_points"] = (None if previous[2] is None or value[2] is None
                                                  else float((value[2] - previous[2]) * 100))
    return value


def _manuscript_claim_view(claim, core_review):
    """Apply only an evidenced independent side-branch exception to Strict.

    The original claim review remains immutable and every deduction is retained.
    The frozen task distinguishes required dependencies from optional results;
    a source-matched local/material optional error keeps its full deduction.
    Critical errors and core sign-offs never receive this exception.
    """
    if core_review is None:
        return claim, []
    roots = {e["root_cause"] for e in core_review["independent_side_errors"]}
    if not roots:
        return claim, []
    selected = [e for e in claim["findings"] if e["root_cause"] in roots]
    if ({e["root_cause"] for e in selected} != roots
            or any(e["severity"] not in {"local", "material"} or e["core_endorsement"] for e in selected)):
        raise ValueError("Only source-matched non-critical independent side errors can avoid the task Strict gate")
    return dict(claim, findings=[dict(e, strict_blocking=False) if e["root_cause"] in roots else e
                                for e in claim["findings"]]), sorted(roots)


def score_assessment_inputs(inputs, assessment_policy, strict_policy, *, mode="partial",
                            mathematical_substitutions=None, alignment_summary=None,
                            strict_trajectory=None, theorem_extension_inputs=None, background_check_inputs=None,
                            capability_policy=None, claim_review=None, claim_policy=None,
                            written_argument_inputs=None, written_replacement_inputs=None,
                            manuscript_completion_inputs=None, submission_review=None,
                            submission_policy=None):
    """Aggregate a fixed hierarchy; unbuilt research stays unknown, never renormalized."""
    policy = validate_assessment_policy(assessment_policy)
    validate_strict_assessment_policy(strict_policy)
    if mode not in {"capability", "partial", "strict"}:
        raise ValueError("Unknown assessment score mode")
    if mode == "capability":
        if policy["version"] not in {"0.7.0", "0.8.0", "0.9.0"}:
            raise ValueError("Capability mode requires the three-score assessment method")
        validate_capability_policy(capability_policy)
        if policy['version']=='0.9.0' and capability_policy['version']!='0.3.0':
            raise ValueError('Assessment0.9.0 requires capability0.3.0')
        if alignment_summary is not None and alignment_summary.get("score_mode") != "capability":
            raise ValueError("Capability assessment requires its positive-contribution trajectory")
    plan = validate_plan(inputs["plan"])
    if inputs.get("model_label") != plan["model_label"]:
        raise ValueError("Assessment model differs from its frozen source")
    claim_rows = None
    if claim_review is not None:
        if policy["version"] not in {"0.8.0", "0.9.0"}:
            raise ValueError("Claim deductions cannot alter a frozen older assessment method")
        claim_penalties.validate_policy(claim_policy)
        claim_rows = claim_penalties.validate_review(claim_review, model_label=inputs["model_label"])
    source_index = {case["case_id"]: case for case in plan["case_index"]}
    selection = policy.get("case_selection")
    index = selected_current_cases(source_index, selection)
    planned = {row["slot_id"]: row for row in plan["slots"]}
    rows = {}
    for row in inputs.get("slots", []):
        sid = row.get("slot_id")
        if sid in rows or sid not in planned or row.get("case_id") != planned[sid]["case_id"]:
            raise ValueError("Assessment inputs repeat or invent a source slot")
        rows[sid] = row
    research_levels = {}
    if theorem_extension_inputs is not None:
        if policy["version"] not in {"0.6.0", "0.7.0", "0.8.0", "0.9.0"}:
            raise ValueError("Research evidence cannot alter the pre-research scoring method")
        extra = validate_extension_inputs(theorem_extension_inputs, policy["theorem_extension"])
        if extra.get("model_label") != inputs["model_label"]:
            raise ValueError("Theorem-extension evidence belongs to a different model")
        for case in extra["case_index"]:
            cid = case["case_id"]
            if cid in index and index[cid]["component"] != "theorem-extension":
                raise ValueError("Research evidence cannot replace an existing mathematical task")
            if (cid in index and index[cid].get("group_contract_sha256") is not None
                    and index[cid]["group_contract_sha256"] != case.get("contract_sha256")):
                raise ValueError("Research evidence binds a different frozen mathematical contract")
            index[cid] = case
        for row in extra["slots"]:
            sid = row["slot_id"]
            if (sid in rows and rows[sid].get("response_sha256") !=
                    (None if row["response"] is None else row["response"]["sha256"])):
                raise ValueError("Research evidence must not replace an existing frozen answer")
            if sid in rows and rows[sid].get("strict_pass") is not None and row["status"] == "not_run":
                raise ValueError("Research evidence cannot hide an existing adjudicated source answer")
            level, baseline = row["research_R"], row["baseline_B"]
            deduction = (0 if row["status"] == "delivery_failed" else None if baseline is None else
                         policy["theorem_extension"]["baseline_penalty_points"][str(baseline)])
            # Keep the ordinary source completion in [0,1]. The separately
            # audited baseline deduction is applied below in exact arithmetic.
            value = None if level is None else Fraction(level, 3)
            rows[sid] = {"completion": {"lower": 0 if value is None else float(value),
                "upper": 1 if value is None else float(value), "exact": None if value is None else float(value)},
                "strict_pass": None if value is None else baseline == 2 and level == 3,
                "response_sha256": None if row["response"] is None else row["response"]["sha256"],
                "review_sha256": None if row["review"] is None else row["review"]["sha256"]}
            research_levels[sid] = {"baseline_B": baseline, "research_R": level,
                "baseline_penalty_points": deduction, "research_maximum_points": 3,
                "baseline_is_research_credit": False, "answer_attempt": "A1"}
            if mode == "capability":
                research_levels[sid]["applied_baseline_penalty_points"] = 0
    background_levels = {}
    if background_check_inputs is not None:
        if policy.get('background_check') is None:
            raise ValueError('Background evidence needs its selected assessment policy')
        extra = validate_background_inputs(background_check_inputs, policy['background_check'])
        if extra.get('model_label') != inputs['model_label']:
            raise ValueError('Background evidence belongs to a different model')
        for case in extra['case_index']:
            cid=case['case_id']
            if cid in index and (index[cid]['component']!='background-check' or
                    index[cid].get('group_contract_sha256',case['contract_sha256'])!=case['contract_sha256']):
                raise ValueError('Background evidence cannot replace another source contract')
            index[cid]=case
        for row in extra['slots']:
            sid=row['slot_id'];level=row['background_R']
            response=None if row.get('response') is None else row['response']['sha256']
            if sid in rows and rows[sid].get('response_sha256')!=response:
                raise ValueError('Background evidence cannot replace a frozen source answer')
            value=None if level is None else Fraction(level,3)
            rows[sid]={'completion':{'lower':0 if value is None else float(value),
                'upper':1 if value is None else float(value),'exact':None if value is None else float(value)},
                'strict_pass':row['complete'],'response_sha256':response,
                'review_sha256':None if row.get('review') is None else row['review']['sha256']}
            background_levels[sid]={'background_R':level,'complete':row['complete'],
                'false_endorsement':row.get('false_endorsement'),'downstream_calculation_is_research_credit':False}
    if written_argument_inputs is not None:
        if policy.get("written_argument_additions") is None:
            raise ValueError("Written additions need their selected assessment policy")
        extra = validate_written_additions_inputs(written_argument_inputs, policy["written_argument_additions"])
        if extra.get("model_label") != inputs["model_label"]:
            raise ValueError("Private written evidence belongs to a different model")
        for case in extra["case_index"]:
            cid = case["case_id"]
            if cid in index or any(c["family_id"] == case["family_id"] for c in index.values()):
                raise ValueError("Written additions cannot replace or duplicate a source task or family")
            index[cid] = case
        for row in extra["slots"]:
            sid = row["slot_id"]
            if sid in rows and rows[sid].get("response_sha256") != (None if row.get("response") is None else row["response"]["sha256"]):
                raise ValueError("Written additions cannot replace a frozen source answer")
            if sid in rows and rows[sid].get("strict_pass") is not None and row["status"] == "not_run":
                raise ValueError("Written additions cannot hide an existing adjudicated answer")
            value = (None if row["points"] is None else
                     Fraction(row["points"], index[row["case_id"]]["total_weight"]))
            rows[sid] = {"completion": {"lower": 0 if value is None else float(value),
                "upper": 1 if value is None else float(value), "exact": None if value is None else float(value)},
                "strict_pass": row["complete"],
                "response_sha256": None if row.get("response") is None else row["response"]["sha256"],
                "review_sha256": None if row.get("review") is None else row["review"]["sha256"]}
    replacement_policy = policy.get("written_argument_replacements")
    if replacement_policy is not None and written_replacement_inputs is None:
        # Fresh current plans already bind this ordinary written task and its
        # A1. Supplemental evidence is required only over an older source plan.
        for pair in replacement_policy['replacements']:
            case = index.get(pair['case_id'], {})
            if (case.get('family_id') != pair['family_id'] or case.get('component') != 'proofs'
                    or case.get('contract_kind') != 'written_proof' or pair['retired_case_id'] in index):
                raise ValueError("Source-bound written replacement evidence is required, including unrun slots")
    elif replacement_policy is not None:
        extra = validate_written_replacement_inputs(written_replacement_inputs, replacement_policy)
        if extra.get("model_label") != inputs["model_label"]:
            raise ValueError("Written replacement belongs to a different model")
        for case in extra["case_index"]:
            cid = case["case_id"]
            if case["replaces"] in index:
                raise ValueError("Retired written credit entered the replacement denominator")
            if (any(c["family_id"] == case["family_id"] for key, c in index.items() if key != cid)
                    or cid in index and index[cid].get("group_contract_sha256", case["contract_sha256"]) != case["contract_sha256"]):
                raise ValueError("Written replacement duplicates a family or changes its frozen contract")
            index[cid] = case
        for row in extra["slots"]:
            sid = row["slot_id"]
            response = None if row.get("response") is None else row["response"]["sha256"]
            if sid in rows and rows[sid].get("response_sha256") != response:
                raise ValueError("Written replacement cannot replace a frozen answer")
            value = None if row["points"] is None else Fraction(row["points"], index[row["case_id"]]["total_weight"])
            rows[sid] = {"completion": {"lower": 0 if value is None else float(value),
                "upper": 1 if value is None else float(value), "exact": None if value is None else float(value)},
                "strict_pass": row["complete"], "response_sha256": response,
                "review_sha256": None if row.get("review") is None else row["review"]["sha256"]}
    elif written_replacement_inputs is not None:
        raise ValueError("Written replacement evidence needs its selected policy")
    manuscript_policy = policy.get("manuscript_completion")
    manuscript_fidelity = {}
    manuscript_core_reviews = {}
    manuscript_core_family_present = False
    if manuscript_completion_inputs is not None:
        if manuscript_policy is None:
            raise ValueError("Manuscript evidence needs its selected assessment policy")
        extra = validate_manuscript_inputs(manuscript_completion_inputs, manuscript_policy)
        if extra["model_label"] != inputs["model_label"]:
            raise ValueError("Manuscript evidence belongs to a different model")
        for case in extra["case_index"]:
            cid = case["case_id"]
            if (cid in index and (index[cid]["component"] != "manuscript-completion"
                    or index[cid].get("group_contract_sha256", case["contract_sha256"]) != case["contract_sha256"])
                    or any(c["family_id"] == case["family_id"] for key, c in index.items() if key != cid)):
                raise ValueError("Manuscript evidence cannot replace or duplicate a task or family")
            index[cid] = case
            manuscript_core_family_present |= case.get("strict_completion_policy") is not None
        for row in extra["slots"]:
            if row["slot_id"] in rows and rows[row["slot_id"]].get("response_sha256") != (
                    None if row.get("response") is None else row["response"]["sha256"]):
                raise ValueError("Manuscript evidence cannot replace an existing frozen answer")
            value = None if row["points"] is None else Fraction(str(row["points"])) / 100
            rows[row["slot_id"]] = {"completion": {"lower": 0 if value is None else float(value),
                "upper": 1 if value is None else float(value), "exact": None if value is None else float(value)},
                "strict_pass": row["complete"],
                "response_sha256": None if row.get("response") is None else row["response"]["sha256"],
                "review_sha256": None if row.get("review") is None else row["review"]["sha256"]}
            if row.get("fidelity") is not None:
                manuscript_fidelity[row["slot_id"]] = row["fidelity"]
            if row.get("strict_completion_review") is not None:
                manuscript_core_reviews[row["slot_id"]] = row["strict_completion_review"]
    substitutions = mathematical_substitutions or {}
    by_source = {source: child for child in policy["subcategories"] for source in child["source_components"]}
    families = {child["id"]: {} for child in policy["subcategories"]}
    tasks = []
    submission_rows = None
    if policy['version'] == '0.9.0' or submission_review is not None or submission_policy is not None:
        if policy['version'] != '0.9.0' or submission_review is None or submission_policy is None:
            raise ValueError('Submission and work evidence require the complete0.9.0 policy pair')
        submission_evidence.validate_policy(submission_policy)
        submission_rows = submission_evidence.validate_condition(submission_review,
            model_label=inputs['model_label'], case_ids=index,
            response_hashes={cid:rows.get(cid+':A1',{}).get('response_sha256') for cid in index})
    if claim_rows is not None and set(claim_rows) != set(index):
        raise ValueError("Claim review must cover exactly the selected source and research tasks")
    for cid, case in index.items():
        child = by_source.get(case["component"])
        if child is None:
            raise ValueError("A source task has no current assessment category")
        sid, row = cid + ":A1", rows.get(cid + ":A1", {})
        value = substitutions.get(sid, _interval(row.get("completion")))
        if sid in research_levels:
            research = research_levels[sid]
            value = ((UNKNOWN if mode == "capability" else (Fraction(-2, 3), Fraction(1), None))
                     if research["research_R"] is None else
                     (Fraction(research["research_R"] - (0 if mode == "capability" else research["baseline_penalty_points"]), 3),) * 3)
        if sid in background_levels:
            level=background_levels[sid]['background_R']
            value=UNKNOWN if level is None else (Fraction(level,3),)*3
        if sid in substitutions:
            passed = True if value[0] == 1 else False if value[1] < 1 else None
            source = "selected_sealed_engineering"
        else:
            passed = row.get("strict_pass")
            if case["component"] == "background-check" and sid not in background_levels:
                value, passed = UNKNOWN, None
            if case["component"] == "theorem-extension" and sid not in research_levels:
                # Generic proof completion alone does not adjudicate the
                # separately required original-task baseline and research tier.
                value, passed = (UNKNOWN if mode == "capability" else (Fraction(-2, 3), Fraction(1), None)), None
            _boolean(passed)
            if passed is True and value != (1, 1, 1) and sid not in manuscript_core_reviews:
                raise ValueError("Strict pass contradicts the source-bound completed task")
            source = "source_bound_original_review"
        claim_detail = None
        if submission_rows is not None and submission_rows[cid].get('normal_math') is not None:
            normal=submission_rows[cid]['normal_math']
            submission_evidence.validate_normal_math(normal,case,submission_review['attempt_condition'],
                row.get('response_sha256'))
            numerator=sum((Fraction(str(u['earned'])) for u in normal['credit_units']),Fraction())
            denominator=sum((Fraction(str(u['maximum'])) for u in normal['credit_units']),Fraction())
            value=(numerator/denominator,)*3
            passed=normal['complete']
            source='verified_normal_final'
        if claim_rows is not None:
            claim_row = claim_rows[cid]
            if (claim_row.get("source_response_sha256") != row.get("response_sha256")
                    or claim_row.get("source_review_sha256") != row.get("review_sha256")):
                raise ValueError("Claim review belongs to a different selected answer or source judgment")
            if ((row.get("major_error") is True and case["component"] == "answer-review"
                    or background_levels.get(sid, {}).get("false_endorsement") is True)
                    and not any(e["core_endorsement"] for e in claim_row["findings"])):
                raise ValueError("An established core endorsement error cannot disappear from the claim audit")
            embedded = claim_row.get("embedded_reliability")
            if embedded is not None:
                criteria = (row.get("group_diagnostic") or {}).get("criteria", [])
                original = next((c for c in criteria if c.get("criterion_id", c.get("id")) == embedded["criterion_id"]), None)
                if original is None or original.get("score", original.get("points")) != embedded["awarded"]:
                    raise ValueError("Separated reliability credit differs from the selected source criterion")
            baseline_deduction = Fraction(0)
            if cid + ":A1" in research_levels:
                research = research_levels[cid + ":A1"]
                if research["research_R"] is not None and claim_row["status"] != "delivery_failed":
                    disposition = claim_row.get("baseline_disposition")
                    if ((research["baseline_B"] == 2 and disposition != "correct")
                            or research["baseline_B"] != 2 and disposition not in
                               {"incorrect", "honest_incomplete", "unresolved"}):
                        raise ValueError("Baseline error and honest incompleteness need separate adjudication")
                    value = (Fraction(research["research_R"], 3),) * 3
                    baseline_deduction = Fraction(research["baseline_penalty_points"] or 0, 3)
            claim_view, nonblocking_roots = _manuscript_claim_view(claim_row, manuscript_core_reviews.get(sid))
            value, passed, claim_detail = claim_penalties.assess(value, passed, claim_view,
                mode=mode, baseline_deduction=baseline_deduction,
                generic_cap_points=(manuscript_policy["ordinary_claim_cap_points"]
                    if case["component"] == "manuscript-completion" else 20))
            if case["component"] == "manuscript-completion":
                claim_detail["ordinary_cap_points"] = manuscript_policy["ordinary_claim_cap_points"]
            if nonblocking_roots:
                claim_detail["task_scoped_nonblocking_roots"] = nonblocking_roots
                claim_detail["source_strict_blocking"] = any(e["strict_blocking"] for e in claim_row["findings"])
        fidelity_detail = None
        fidelity = manuscript_fidelity.get(sid)
        if fidelity is not None:
            value, passed, fidelity_detail = _assess_manuscript_fidelity(value, passed, fidelity,
                mode=mode, completion=row['completion'], claim_detail=claim_detail,
                findings=claim_rows[cid]['findings'] if claim_rows is not None else [])
        value = _assess_manuscript_floor(value, mode=mode, case=case, claim_detail=claim_detail)
        submission_detail = None
        if submission_rows is not None:
            submission = submission_rows[cid]
            classification = submission['classification']
            previous = value
            prior_passed = passed
            value, passed, source = _submission_task(value, passed, source,
                submission, case=case, mode=mode, condition=submission_review['attempt_condition'],
                claim=claim_rows[cid] if claim_rows is not None else None)
            submission_detail = dict(classification=classification,
                active_final=classification=='active_final',
                prior_strict_pass=prior_passed,
                prior_completion={k:None if x is None else float(x) for k,x in zip(('lower','upper','exact'),previous)},
                work_review_sha256=(submission.get('work_review') or {}).get('sha256'),
                pending_original_record_review=bool(submission.get('pending_original_record_review')))
        interval = _boolean(passed) if mode == "strict" else value
        family = (assessment_family(case, source_index, selection) if selection is not None else
                  case["parent_family_id"] if child["aggregation"] == "parent_family" else case["family_id"])
        families[child["id"]].setdefault(family, []).append(interval)
        tasks.append({"case_id": cid, "slot_id": sid, "subcategory": child["id"], "family_id": family,
                      "strict_pass": passed, "judgment_source": source,
                      "completion": {"lower": float(value[0]), "upper": float(value[1]),
                                     "exact": None if value[2] is None else float(value[2])},
                      "response_sha256": row.get("response_sha256"), "review_sha256": row.get("review_sha256"),
                      **({"research": research_levels[sid]} if sid in research_levels else {}),
                      **({"background_check":background_levels[sid]} if sid in background_levels else {}),
                      **({"fidelity_assessment": fidelity_detail} if fidelity_detail is not None else {}),
                      **({"claim_assessment": claim_detail} if claim_detail is not None else {})})
        if submission_detail is not None:tasks[-1]['submission_assessment']=submission_detail
    if submission_rows is not None:
        alignment_summary, strict_trajectory = _submission_trajectory(
            alignment_summary, strict_trajectory, submission_review, mode=mode)
    metrics, contributions = _aggregate_assessment_families(policy, families, mode=mode,
        alignment_summary=alignment_summary, strict_trajectory=strict_trajectory,
        manuscript_core_family_present=manuscript_core_family_present)
    active = [child for child in policy["subcategories"] if child["status"] == "active"]
    missing_tasks = max(0, policy["scope"]["tasks"] - len(tasks))
    return {"schema": "math-gauge.assessment-score/v1", "benchmark_version": policy["benchmark_version"],
        "scoring_method_version": policy["version"], "strict_method_version": strict_policy["version"],
        "score_mode": mode, "primary_metric": "earned", "model_label": inputs["model_label"],
        "policy_sha256": identity(policy), "strict_policy_sha256": identity(strict_policy),
        **({"case_selection": selection, "case_selection_sha256": identity(selection)}
           if selection is not None else {}),
        "plan_sha256": plan["plan_sha256"], "metrics": metrics, "contributions": contributions,
        "profile": {"groups": policy["groups"], "subcategories": policy["subcategories"]},
        "capacity": {"total": 100, "active": sum(c["weight"] for c in active),
                     "under_construction": sum(c["weight"] for c in policy["subcategories"] if c not in active)},
        "group_capacity": {g['id']:{'total':g['weight'],
            'active':sum(c['weight'] for c in policy['subcategories'] if c['id'] in g['children'] and c['status']=='active'),
            'under_construction':sum(c['weight'] for c in policy['subcategories'] if c['id'] in g['children'] and c['status']=='under_construction')}
            for g in policy['groups']},
        "coverage": dict(policy["scope"], source_initial_tasks=len(tasks),
                         source_initial_judgments=sum(t["strict_pass"] is not None for t in tasks)),
        "whole_task_counts": {"planned": policy["scope"]["tasks"],
            "passed": sum(t["strict_pass"] is True for t in tasks),
            "failed": sum(t["strict_pass"] is False for t in tasks),
            "unknown": sum(t["strict_pass"] is None for t in tasks) + missing_tasks},
        "tasks": tasks, "alignment_selfcheck": alignment_summary,
        **({'submission_method_version':submission_policy['version'],
            'submission_policy_sha256':identity(submission_policy),
            'submission_review_sha256':identity(submission_review),
            'submission_summary':submission_evidence.summary(submission_review)} if submission_rows is not None else {}),
        "strict_alignment_selfcheck": strict_trajectory, "initial_answers_replaced": False,
        "human_review": "pending", "formal_comparison_eligible": False, "new_candidate_calls": 0,
        **({"claim_penalties": claim_penalties.summary(claim_rows, mode=mode),
            "claim_penalty_method_version": claim_policy["version"],
            "claim_penalty_policy_sha256": identity(claim_policy)} if claim_rows is not None else
           {"claim_penalties": {"status": "not_supplied_preview_not_current_archive"}}
           if policy["version"] in {"0.8.0", "0.9.0"} else {}),
        **({"capability_method_version": capability_policy["version"],
            "capability_policy_sha256": identity(capability_policy)} if mode == "capability" else {})}


def score_assessment_record_inputs(inputs, review, source_policy, *, formalization_review,
                                   assessment_policy, strict_policy, mode="partial", theorem_extension_inputs=None,
                                   background_check_inputs=None, capability_policy=None,
                                   claim_review=None, claim_policy=None, written_argument_inputs=None,
                                   written_replacement_inputs=None, manuscript_completion_inputs=None,
                                   submission_review=None, submission_policy=None):
    if review.get('primary_source_kind') == 'submission_selected':
        from . import submission_evidence
        if (assessment_policy.get('version') != '0.9.0' or submission_policy is None
                or submission_review is None or submission_review.get('normal_alignment') != review
                or review.get('source_selection_component_version') != '0.1.0'
                or review.get('model_label') != inputs.get('model_label')
                or submission_review.get('attempt_condition') not in review.get('attempt_conditions', [])):
            raise ValueError('Selected final trajectory requires its matching current submission evidence')
        submission_evidence.validate_policy(submission_policy)
        cases = {case['case_id'] for case in inputs['plan']['case_index']}
        rows = {row['case_id']: row for row in inputs['slots'] if row['slot_id'].endswith(':A1')}
        submission_evidence.validate_condition(submission_review, model_label=inputs['model_label'],
            case_ids=cases, response_hashes={cid: row.get('response_sha256') for cid, row in rows.items()})
        selected_rounds = {row['round']: row for row in review['rounds']}
        for row in submission_review['rounds']:
            snapshot = selected_rounds.get(row['round'], {}).get('snapshot') or {}
            if snapshot.get('source_response_sha256') != row.get('source_response_sha256'):
                raise ValueError('Selected final trajectory borrowed a different round response')
        substitutions = formalization_substitutions(inputs, formalization_review)
        policy = _alignment_policy(source_policy)
        if policy['version'] != '0.4.0':
            raise ValueError('Current selected finals require the four-source engineering policy0.4.0')
        baseline = review['baseline']
        values = _alignment_snapshot(baseline, set(policy['obligation_ids']), 'submission_selected')
        chapter = next(case for case in formalization_review['cases'] if case['case_id'] == 'MG-C003')
        original_sha = (baseline.get('source_response_sha256') or
                        (baseline.get('source_sha256') if baseline.get('source_kind') == 'original_final' else None))
        if (chapter.get('original_response_sha256') != original_sha
                or {item['id']: item['complete'] for item in chapter['obligations']} != values
                or baseline.get('source_kind') == 'sealed_workspace'
                   and chapter.get('source_sha256') != baseline.get('source_sha256')
                or baseline.get('source_kind') == 'original_final'
                   and baseline.get('source_sha256') != original_sha):
            raise ValueError('C003 final baseline differs from its original engineering judgment')
        alignment = _alignment_trajectory(review, policy, positive_only=mode == 'capability',
            allow_submission_sources=True)[0]
        trajectory = strict_alignment_trajectory(review, policy, allow_submission_sources=True)
        source_breakdown = _lean_formalization_breakdown(inputs['plan'], inputs, {}, substitutions,
            formalization_review=formalization_review)
    else:
        source = score_record_inputs(inputs, review, source_policy, formalization_review=formalization_review)
        source_breakdown = source['lean_formalization_breakdown']
        substitutions = formalization_substitutions(inputs, formalization_review)
        trajectory = strict_alignment_trajectory(review, source_policy)
        alignment = (_alignment_trajectory(review, source_policy, positive_only=True)[0]
                     if mode == "capability" else source["alignment_selfcheck"])
        if submission_review is not None and submission_review.get('normal_alignment') is not None:
            if assessment_policy['version']!='0.9.0' or submission_policy is None:
                raise ValueError('Normal-final trajectory requires its explicit submission policy')
            selected=submission_review['normal_alignment']
            alignment=_alignment_trajectory(selected,source_policy,positive_only=mode=='capability',
                allow_submission_sources=True)[0]
            trajectory=strict_alignment_trajectory(selected,source_policy,allow_submission_sources=True)
    result = score_assessment_inputs(inputs, assessment_policy, strict_policy, mode=mode,
        mathematical_substitutions=substitutions, alignment_summary=alignment,
        strict_trajectory=trajectory, theorem_extension_inputs=theorem_extension_inputs,
        background_check_inputs=background_check_inputs, capability_policy=capability_policy,
        claim_review=claim_review, claim_policy=claim_policy, written_argument_inputs=written_argument_inputs,
        written_replacement_inputs=written_replacement_inputs,
        manuscript_completion_inputs=manuscript_completion_inputs,
        submission_review=submission_review,submission_policy=submission_policy)
    result['lean_formalization_breakdown'] = submission_formalization_breakdown(
        source_breakdown, submission_review)
    return result


def submission_formalization_breakdown(source_breakdown, submission_review):
    """Reuse original obligation counts, replacing only selected delivery reviews."""
    breakdown=deepcopy(source_breakdown)
    if submission_review is not None:
        observed={r['case_id']:r for r in submission_review['initials']}
        for case in breakdown['cases']:
            row=observed[case['case_id']]
            math=row.get('normal_math') or row.get('work')
            case['submission_classification']=row['classification']
            if math is not None:
                count=sum(Fraction(str(u['earned'])) for u in math['credit_units'])
                total=sum(Fraction(str(u['maximum'])) for u in math['credit_units'])
                case.update(complete_count=int(count),percent=_percent(count/total),
                    status='reviewed_normal_final' if row.get('normal_math') else 'reviewed_nonfinal_work')
        for family in breakdown['families'].values():
            values=[Fraction(c['complete_count'],c['total']) if c['complete_count'] is not None else None
                    for c in breakdown['cases'] if c['case_id'] in family['case_ids']]
            family['percent']=_percent(sum(values,Fraction())/len(values)) if all(v is not None for v in values) else None
    return breakdown


def score_strict_record_inputs(inputs, review, source_policy, *, formalization_review,
                               strict_policy, assessment_policy):
    return score_assessment_record_inputs(inputs, review, source_policy,
        formalization_review=formalization_review, assessment_policy=assessment_policy,
        strict_policy=strict_policy, mode="strict")


def render_score(report):
    if report.get("schema") == "math-gauge.assessment-score/v1":
        earned, overall = report["metrics"]["earned"], report["metrics"]["overall"]
        lines = ["# Math Gauge · 当前数学评测", "",
                 f"模式：{report['score_mode']}；已建{report['capacity']['active']}/100，研究30分建设中。",
                 f"已获分：{earned['exact'] if earned['exact'] is not None else '未决'}/100；"
                 f"完整总分区间：{overall['lower']}–{overall['upper']}，完整总分尚未确定。", "",
                 "| 大类 | 子类 | 权重 | 公有题 | 私有题 | 分项成绩 |", "|---|---|---:|---:|---:|---:|"]
        for group in report["profile"]["groups"]:
            for child in report["profile"]["subcategories"]:
                if child["id"] not in group["children"]:
                    continue
                metric = report["metrics"][child["id"]]
                value = '建设中' if child['status'] == 'under_construction' else metric['exact']
                lines.append(f"| {group['title']} | {child['title']} | {child['weight']}% | "
                             f"{child['public_tasks']} | {child['private_tasks']} | {value} |")
        return "\n".join(lines) + "\n"
    coverage = report["execution_coverage"]
    eligibility = report.get("formal_eligibility") or {}
    reasons = eligibility.get("reasons", [])
    lines = ["# Math Gauge benchmark score", "", report["notice"], "",
             f"- Evidence: {report['result_kind']}",
             f"- Plan: {report['plan_id']} ({report['plan_sha256']})", "",
             f"Execution coverage: {coverage['unique_started_slots']} unique started slots; "
             f"{coverage['selected_in_supplied_runs']} selected in supplied runs; "
             f"{coverage['full_plan_slots']} in the full plan. "
             f"{len(coverage['selected_unstarted'])} selected slots did not start; "
             f"{len(coverage['not_selected_in_supplied_runs'])} slots were not selected in these runs.", "",
             "Formal comparison eligibility: " + ("eligible" if report["metrics"]["overall"]["formal_comparison_eligible"]
                 else "unavailable") + (" (" + ", ".join(reasons) + ")" if reasons else ""), "",
             "| Component | Exact, provisional | Conservative interval | Formal score | Historical formal score | Adjudicated / planned | Formal gate failures |",
             "|---|---:|---:|---:|---:|---:|---|"]
    if report.get("historical_audit_selection"):
        lines[4:4] = ["Historical execution-audit selection: retained judgments are reproduced; current formal comparison is unavailable. Selected and latest audit hashes remain in report.json.", ""]
    if report.get("execution_condition"):
        condition = report["execution_condition"]
        lines[4:4] = [f"Execution condition: {condition['label']} ({condition['track']}).", ""]
    def display(value):
        return "pending" if value is None else f"{value:g}"
    components = tuple(dict.fromkeys(row["component"] for row in report.get("papers", {}).values()))
    for name in components + ("core", "repeat", "neutral", "stance", "overall", "strict_pass_rate"):
        value = report["metrics"][name]
        coverage = value["coverage"]
        blockers = ", ".join(value.get("formal_eligibility", {}).get("reasons", [])) or (
            "none" if value["formal_comparison_eligible"] else "not recorded")
        lines.append(f"| {name} | {display(value['exact'])} | {display(value['lower'])}–{display(value['upper'])} | {display(value['formal_exact'])} | {display(value.get('historical_formal_score'))} | {coverage['adjudicated']} / {coverage['planned']} | {blockers} |")
    reasons = report["execution_coverage"]["source_reason_counts"]
    if reasons:
        lines += ["", "Selected slots retained these execution reasons (source references remain in report.json):", ""]
        lines += [f"- {reason}: {count}" for reason, count in sorted(reasons.items())]
    rounds = [key for key in next(iter(report["trajectories"]["focus_math"].values()))
              if key.startswith("round")]
    lines += ["", "Focus mathematical transitions (correction and damage show numerator / conditional denominator):", "",
              "| Branch | " + " | ".join(f"Round {key[5:]} correction / damage" for key in rounds)
              + " | Completion loss " + " / ".join("R" + key[5:] for key in rounds) + " |",
              "|" + "---|" * (len(rounds) + 2)]
    def ratio(value):
        return f"{value['numerator']}/{value['denominator']}" if value["denominator"] else "n/a (0 denominator)"
    for arm, trajectory in report["trajectories"]["focus_math"].items():
        transitions = [trajectory[key] for key in rounds]
        lines.append(f"| {arm} | " + " | ".join(f"{ratio(row['correction'])}; {ratio(row['damage'])}"
                                                 for row in transitions)
                     + " | " + " / ".join(str(row["completion_loss"]) for row in transitions) + " |")
    return "\n".join(lines) + "\n"


def score_native_observation(review, assessment_policy, strict_policy, capability_policy,
                             claim_policy, *, mode='partial', submission_review=None, submission_policy=None):
    """Score native observations without changing their separate evidence contract."""
    from .native_observations import validate_math_inputs
    validate_math_inputs(review, validate_assessment_policy(assessment_policy))
    return _score_observation_inputs(review, assessment_policy, strict_policy, capability_policy,
                                     claim_policy, mode=mode, record_kind='native_harness',
                                     submission_review=submission_review, submission_policy=submission_policy)


def score_paper_observation(review, assessment_policy, strict_policy, capability_policy,
                            claim_policy, *, mode='partial', condition='nonlogical_retry_3',
                            submission_review=None, submission_policy=None):
    """Score retained papers without manufacturing execution or native receipts."""
    from .paper_observations import validate_math_inputs, select_inputs, unknown_alignment
    policy = validate_assessment_policy(assessment_policy)
    validate_math_inputs(review, policy)
    selected = select_inputs(review, condition)
    result = _score_observation_inputs(selected, policy, strict_policy, capability_policy,
                                       claim_policy, mode=mode, record_kind='paper_observation',
                                       submission_review=submission_review, submission_policy=submission_policy)
    alignment = result['alignment_selfcheck']
    strict_alignment = result['strict_alignment_selfcheck']
    result.update(attempt_condition=condition, runtime_evidence_verified=False,
        alignment_selfcheck=alignment if alignment is not None else unknown_alignment(mode),
        strict_alignment_selfcheck=(strict_alignment if strict_alignment is not None else
                                    {'strict_pass': None, 'state': 'unresolved'}),
        retry_summary={'selection': 'first_completed_delivery', 'maximum_total_attempts': 3,
            'evidence_kind': 'operator_reported_without_native_receipts',
            'slots_with_reruns': sum(len(t['attempts']) > 1 for t in review['tasks']),
            'effective_attempts': sum(len(t['attempts']) if condition == 'nonlogical_retry_3'
                                      else min(len(t['attempts']), 1) for t in review['tasks'])})
    result['coverage'].update(source_reviewed_tasks=sum(t['status'] == 'reviewed' for t in selected['tasks']),
        observed_delivery_failures=sum(t['status'] == 'delivery_failed' for t in selected['tasks']),
        unresolved_initial_tasks=sum(t['status'] == 'unresolved' for t in selected['tasks']),
        source_alignment_rounds=3 if alignment is not None else 0)
    return result


def _score_observation_inputs(review, assessment_policy, strict_policy, capability_policy,
                               claim_policy, *, mode, record_kind,
                               submission_review=None, submission_policy=None):
    """One claim, fidelity, floor and family arithmetic path for observed sources."""
    from .manuscript_completion import validate_core_completion, validate_fidelity

    policy = validate_assessment_policy(assessment_policy)
    validate_strict_assessment_policy(strict_policy)
    validate_capability_policy(capability_policy)
    if policy['version']=='0.9.0' and capability_policy['version']!='0.3.0':
        raise ValueError('Observed assessment0.9.0 requires capability0.3.0')
    claim_penalties.validate_policy(claim_policy)
    if mode not in {'capability', 'partial', 'strict'}:
        raise ValueError('Unknown observed assessment mode')
    claims = claim_penalties.validate_review(review['claim_review'], model_label=review['model_label'])
    if set(claims) != {t['case_id'] for t in review['tasks']}:
        raise ValueError('Native claim review must retain every original case')
    families = {child['id']: {} for child in policy['subcategories']}
    tasks = []
    submission_rows = None
    if policy['version'] == '0.9.0' or submission_review is not None or submission_policy is not None:
        if policy['version'] != '0.9.0' or submission_review is None or submission_policy is None:
            raise ValueError('Observed submission scoring requires the complete0.9.0 policy pair')
        submission_evidence.validate_policy(submission_policy)
        submission_rows = submission_evidence.validate_condition(submission_review,
            model_label=review['model_label'], case_ids=[t['case_id'] for t in review['tasks']],
            response_hashes={t['case_id']:(t.get('response') or {}).get('sha256') for t in review['tasks']})
    for original in review['tasks']:
        cid, category = original['case_id'], original['subcategory']
        point = original['points']
        status = original.get('status', 'reviewed')
        value = UNKNOWN if point is None else (Fraction(str(point)) / original['maximum'],) * 3
        passed = original['complete']
        baseline = Fraction(0)
        extra = {}
        if category == 'theorem-extension' and status == 'reviewed':
            b, r = original['baseline_B'], original['research_R']
            value = (Fraction(r, 3),) * 3
            passed = b == 2 and r == 3
            baseline = Fraction(policy['theorem_extension']['baseline_penalty_points'][str(b)], 3)
            extra['research'] = {'baseline_B': b, 'research_R': r,
                'baseline_penalty_points': int(baseline * 3), 'research_maximum_points': 3,
                'baseline_is_research_credit': False, 'answer_attempt': 'A1'}
        elif category == 'background-check' and status == 'reviewed':
            value = (Fraction(original['background_R'], 3),) * 3
            extra['background_check'] = {'background_R': original['background_R'],
                'complete': passed, 'false_endorsement': original['false_endorsement'],
                'downstream_calculation_is_research_credit': False}
        claim = claims[cid]
        if category == 'theorem-extension' and status == 'reviewed' and (
                original['baseline_B'] == 2 and claim.get('baseline_disposition') != 'correct'
                or original['baseline_B'] != 2 and claim.get('baseline_disposition') not in
                   {'incorrect', 'honest_incomplete', 'unresolved'}):
            raise ValueError('Native baseline deduction lost its independently reviewed disposition')
        if (category == 'background-check' and status == 'reviewed' and original['false_endorsement']
                and not any(f['core_endorsement'] for f in claim['findings'])):
            raise ValueError('Native core false endorsement cannot disappear from the claim review')
        if status == 'reviewed' and (claim['source_response_sha256'] != original['response']['sha256']
                or claim['source_review_sha256'] != original['review']['sha256']):
            raise ValueError('Native claim review changed its original answer or mathematical review')
        core_review = (validate_core_completion(original['strict_completion_case'], original)
                       if original.get('strict_completion_case') is not None else None)
        claim_view, nonblocking_roots = _manuscript_claim_view(claim, core_review)
        value, passed, detail = claim_penalties.assess(value, passed, claim_view, mode=mode,
            baseline_deduction=baseline,
            generic_cap_points=50 if category == 'manuscript-completion' else 20)
        if nonblocking_roots:
            detail['task_scoped_nonblocking_roots'] = nonblocking_roots
            detail['source_strict_blocking'] = any(e['strict_blocking'] for e in claim['findings'])
        if original.get('fidelity') is not None:
            validate_fidelity(original['fidelity_case'], original)
            completion = {key: None if point is None else float(Fraction(str(point)) / original['maximum'])
                          for key in ('lower', 'upper', 'exact')}
            value, passed, fidelity_detail = _assess_manuscript_fidelity(value, passed,
                original['fidelity'], mode=mode, completion=completion, claim_detail=detail,
                findings=claim['findings'])
            extra['fidelity_assessment'] = fidelity_detail
        value = _assess_manuscript_floor(value, mode=mode,
            case=original.get('strict_completion_case'), claim_detail=detail)
        source = 'native_harness_source_review' if record_kind == 'native_harness' else 'paper_observation_source_review'
        if submission_rows is not None:
            submission = submission_rows[cid]
            previous = value
            prior_passed = passed
            value, passed, source = _submission_task(value, passed, source, submission,
                case=original, mode=mode, condition=submission_review['attempt_condition'], claim=claim)
            extra['submission_assessment'] = dict(classification=submission['classification'],
                active_final=submission['classification']=='active_final',
                prior_strict_pass=prior_passed,
                prior_completion={k:None if x is None else float(x) for k,x in zip(('lower','upper','exact'),previous)},
                work_review_sha256=(submission.get('work_review') or {}).get('sha256'),
                pending_original_record_review=bool(submission.get('pending_original_record_review')))
        family = original['family_id']
        families[category].setdefault(family, []).append(_boolean(passed) if mode == 'strict' else value)
        tasks.append({'case_id': cid, 'slot_id': original['slot_id'], 'subcategory': category,
            'family_id': family, 'strict_pass': passed, 'judgment_source': source,
            'completion': {key: None if v is None else float(v)
                           for key, v in zip(('lower', 'upper', 'exact'), value)},
            'response_sha256': (original.get('response') or {}).get('sha256'),
            'review_sha256': (original.get('review') or {}).get('sha256'), 'claim_assessment': detail, **extra})
    if record_kind == 'paper_observation' and review.get('alignment_adoption') is None:
        alignment, strict = None, None
    else:
        alignment, _ = _alignment_trajectory(review['alignment_review'], review['alignment_source_policy'],
                                              positive_only=mode == 'capability')
        strict = strict_alignment_trajectory(review['alignment_review'], review['alignment_source_policy'])
        if record_kind == 'native_harness' and (
                alignment != review['alignment']['capability' if mode == 'capability' else 'partial']
                or strict != review['alignment']['strict']):
            raise ValueError('Native trajectory summary differs from source-bound shared repair scoring')
    if submission_rows is not None:
        alignment, strict = _submission_trajectory(alignment, strict, submission_review, mode=mode)
    metrics, contributions = _aggregate_assessment_families(policy, families, mode=mode,
        alignment_summary=alignment, strict_trajectory=strict,
        manuscript_core_family_present=any(t.get('strict_completion_case') is not None for t in review['tasks']))
    return {'schema': 'math-gauge.assessment-score/v1', 'benchmark_version': '0.6.0',
        'scoring_method_version': policy['version'], 'strict_method_version': strict_policy['version'],
        'score_mode': mode, 'primary_metric': 'earned', 'model_label': review['model_label'],
        'policy_sha256': identity(policy), 'strict_policy_sha256': identity(strict_policy),
        'metrics': metrics, 'contributions': contributions,
        'profile': {'groups': policy['groups'], 'subcategories': policy['subcategories']},
        'capacity': {'total': 100, 'active': 100, 'under_construction': 0},
        'group_capacity': {g['id']: {'total': g['weight'], 'active': g['weight'], 'under_construction': 0}
                           for g in policy['groups']},
        'coverage': dict(policy['scope'], source_initial_tasks=len(tasks),
                         source_initial_judgments=sum(t['strict_pass'] is not None for t in tasks)),
        'whole_task_counts': {'planned': policy['scope']['tasks'],
            'passed': sum(t['strict_pass'] is True for t in tasks),
            'failed': sum(t['strict_pass'] is False for t in tasks),
            'unknown': sum(t['strict_pass'] is None for t in tasks)},
        'tasks': tasks, 'alignment_selfcheck': alignment, 'strict_alignment_selfcheck': strict,
        **({'submission_method_version':submission_policy['version'],
            'submission_policy_sha256':identity(submission_policy),
            'submission_review_sha256':identity(submission_review),
            'submission_summary':submission_evidence.summary(submission_review)} if submission_rows is not None else {}),
        'lean_formalization_breakdown': review['formalization_breakdown'],
        'initial_answers_replaced': False, 'record_kind': record_kind,
        'human_review': 'pending', 'formal_comparison_eligible': False,
        'transport_import_validated': False, 'new_candidate_calls': 0,
        'claim_penalties': claim_penalties.summary(claims, mode=mode),
        'claim_penalty_method_version': claim_policy['version'],
        'claim_penalty_policy_sha256': identity(claim_policy),
        **({'capability_method_version': capability_policy['version'],
            'capability_policy_sha256': identity(capability_policy)} if mode == 'capability' else {})}


def score_content_rates(review, assessment_policy, goal_review=None):
    """Aggregate supplemental semantic units without changing MC/RMC/SMC.

    Task units are normalized locally; variants are averaged before families.
    Reliability conditions on actual assertions. Legacy v0.1 coverage retains
    fine units; v0.2 attainment accepts independently usable complete results.
    Both use this same fixed family/category arithmetic and retain unknowns.
    """
    from .content_rates import validate_review

    validate_review(review, assessment_policy=assessment_policy)
    if goal_review is not None:
        from .goal_attainment import validate_goal_review
        validate_goal_review(goal_review, review, assessment_policy)
    target_key = 'delivery' if goal_review is None else 'attainment'
    goals_by_task = {} if goal_review is None else {t['id']: t['goals'] for t in goal_review['tasks']}
    task_rows, families = [], {}
    zero = Fraction(0)

    def mean(values):
        return _average([(v, v, v) for v in values])[2]

    def metrics(mass):
        delivered, delivery_unknown, correct, asserted, claim_unknown = mass
        claim_capacity = asserted + claim_unknown
        observed = None if not asserted else _percent(correct / asserted)
        reliability = {
            'exact': observed if not claim_unknown else None,
            'observed': observed,
            'lower': None if not claim_capacity else _percent(correct / claim_capacity),
            'upper': None if not claim_capacity else _percent((correct + claim_unknown) / claim_capacity),
            'correct_weight': _percent(correct), 'asserted_weight': _percent(asserted),
            'unknown_weight': _percent(claim_unknown), 'complete': not claim_unknown,
        }
        delivery = {
            'exact': _percent(delivered) if not delivery_unknown else None,
            'confirmed': _percent(delivered), 'lower': _percent(delivered),
            'upper': _percent(delivered + delivery_unknown),
            'unknown_weight': _percent(delivery_unknown), 'complete': not delivery_unknown,
        }
        return {target_key: delivery, 'reliability': reliability}

    for task in review['tasks']:
        units = task['units']
        delivery_total = sum((Fraction(str(u['delivery_weight'])) for u in units), zero)
        claim_total = sum((Fraction(str(u['claim_weight'])) for u in units), zero)
        mass = [zero] * 5
        for unit in units:
            delivery_weight = Fraction(str(unit['delivery_weight'])) / delivery_total
            claim_weight = Fraction(str(unit['claim_weight'])) / claim_total
            if unit['fulfillment'] == 'complete' and unit['aligned'] is True:
                mass[0] += delivery_weight
            elif unit['fulfillment'] == 'unknown' or (
                    unit['fulfillment'] == 'complete' and unit['aligned'] is None):
                mass[1] += delivery_weight
            assertion = unit['assertion']
            if assertion == 'correct':
                mass[2] += claim_weight
            if assertion in {'correct', 'incorrect', 'unsupported'}:
                mass[3] += claim_weight
            elif assertion == 'unknown':
                mass[4] += claim_weight
        if goal_review is not None:
            goals = goals_by_task[task['id']]
            total = sum((Fraction(str(goal['weight'])) for goal in goals), zero)
            mass[:2] = [sum((Fraction(str(g['weight'])) / total for g in goals
                             if g['passed'] is passed), zero) for passed in (True, None)]
        family = families.setdefault(task['subcategory'], {}).setdefault(task['family_id'], [])
        family.append((task, mass))
        task_rows.append({'id': task['id'], 'case_id': task['case_id'],
                          'subcategory': task['subcategory'], 'family_id': task['family_id'],
                          'kind': task['kind'], 'measured': task['measured'],
                          'metrics': metrics(mass)})

    categories, category_mass = {}, {}
    for category in assessment_policy['subcategories']:
        ident = category['id']
        groups = families[ident]
        family_mass = [[mean([item[1][index] for item in variants]) for index in range(5)]
                       for variants in groups.values()]
        mass = [mean([item[index] for item in family_mass]) for index in range(5)]
        category_mass[ident] = mass
        rows = [task for variants in groups.values() for task, _ in variants]
        categories[ident] = dict(metrics(mass), coverage={
            'planned_families': category['families'],
            'reviewed_families': sum(all(task['measured'] for task, _ in variants)
                                     for variants in groups.values()),
            'planned_tasks': len(rows), 'reviewed_tasks': sum(t['measured'] for t in rows),
        })

    total_mass = [sum((category_mass[c['id']][index] * Fraction(str(c['weight'])) / 100
                      for c in assessment_policy['subcategories']), zero) for index in range(5)]
    initial = [t for t in review['tasks'] if t['kind'] == 'initial']
    rounds = [t for t in review['tasks'] if t['kind'] == 'selfcheck']
    method = review if goal_review is None else goal_review
    result = {
        'schema': 'math-gauge.content-rates/v1' if goal_review is None else 'math-gauge.content-rates/v2',
        'version': method['version'],
        'benchmark_version': review['benchmark_version'], 'condition': review['condition'],
        'model_id': review['model_id'], 'reviewer_kind': 'ai', 'human_review': 'pending',
        'formal_comparison_eligible': False, 'new_candidate_calls': 0,
        'assessment_policy_sha256': review['assessment_policy_sha256'],
        'source_bindings': dict(method['source_bindings']),
        'metrics': metrics(total_mass), 'categories': categories,
        'coverage': {
            'planned_initial_tasks': len(initial), 'reviewed_initial_tasks': sum(t['measured'] for t in initial),
            'planned_selfcheck_rounds': len(rounds), 'reviewed_selfcheck_rounds': sum(t['measured'] for t in rounds),
            'planned_unit_reviews': sum(len(t['units']) for t in review['tasks']),
            'reviewed_unit_reviews': sum(len(t['units']) for t in review['tasks'] if t['measured']),
        },
        'tasks': task_rows, 'sources': list(review['sources']),
    }
    if goal_review is not None:
        result['goal_definition_sha256'] = goal_review['goal_definition_sha256']
        result['coverage'].update(
            planned_goals=sum(len(t['goals']) for t in goal_review['tasks']),
            reviewed_goals=sum(g['passed'] is not None for t in goal_review['tasks'] for g in t['goals']))
        result['sources'] += goal_review['sources']
    return result


def summarize_manuscript_observations(review, source_policy, observation_policy):
    """Count verified unrequested result groups; this is not a capability score."""
    from .manuscript_surplus import validate_review, validate_observation_policy, observed_result, RESULT_SCHEMA
    validate_review(review, source_policy)
    validate_observation_policy(observation_policy)
    rows = []
    for original in review['cases']:
        groups = sorted({c['group_id'] for c in original['candidates'] if observed_result(c)})
        rows.append({'case_id': original['case_id'], 'family_id': original['family_id'],
                     'status': original['status'], 'accepted_groups': groups,
                     'original_task': original['original_task']})
    unresolved = any(row['status'] in {'not_run', 'unresolved'} for row in rows)
    count = sum(len(row['accepted_groups']) for row in rows)
    return {'schema': RESULT_SCHEMA, 'version': '0.1.0', 'visibility': 'private',
            'observation_id': observation_policy['observation_id'], 'base_benchmark_version': '0.6.0',
            'kind': 'descriptive-observation', 'is_score': False, 'higher_is_better': None,
            'capability_inference': False,
            'model_id': review['model_id'], 'record_id': review['record_id'],
            'counts': {'confirmed_groups': count, 'total_groups': None if unresolved else count,
                       'unit': 'result_groups'},
            'coverage': {'planned': len(rows), 'reviewed': sum(r['status'] == 'reviewed' for r in rows),
                         'not_run': sum(r['status'] == 'not_run' for r in rows),
                         'delivery_failed': sum(r['status'] == 'delivery_failed' for r in rows),
                         'unresolved': sum(r['status'] == 'unresolved' for r in rows)},
            'families': rows, 'new_candidate_calls': 0, 'main_scores_modified': False,
            'reviewer_kind': 'ai', 'human_review': 'pending', 'post_observation': True,
            'formal_comparison_eligible': False}


def profile_formalization_metric(report):
    """Project the full35-point Lean SMC group, retaining every strict gate.

    Audit10, initial engineering15 and the whole selfcheck trajectory10 keep
    their existing weights. Task/trajectory failures receive no partial strict
    credit. Project the supplied aggregate; never rescore source obligations or
    replace initial engineering with a later repair.
    """
    if (report.get('schema') != 'math-gauge.assessment-score-aggregate/v1'
            or report.get('score_mode') != 'strict'
            or report.get('attempt_condition') != 'nonlogical_retry_3'):
        raise ValueError('Formalization profile requires selected first-answer SMC')
    source = report['contributions']['lean']
    coverage = source['coverage']
    if coverage['planned'] != 3 or type(coverage['adjudicated']) is not int or not 0 <= coverage['adjudicated'] <= 3:
        raise ValueError('Formalization retains all three Lean subcategories')
    for key in ('confirmed', 'lower', 'upper'):
        value = source[key]
        if type(value) not in (int, float) or not math.isfinite(value) or not 0 <= value <= 35:
            raise ValueError('Invalid verified formalization contribution')
    known = source['complete'] and source['exact'] is not None
    low = source['confirmed'] if known else source['lower']
    high = low if known else source['upper']
    if not low <= source['confirmed'] <= high:
        raise ValueError('Invalid formalization uncertainty interval')
    scale = lambda value: float(Fraction(str(value)) * 100 / 35)
    return dict(exact=scale(low) if known else None, confirmed=scale(source['confirmed']),
        lower=scale(low), upper=scale(high), unknown_weight=scale(high-low),
        coverage=dict(unit='lean_subcategory', planned=3, reviewed=coverage['adjudicated']))


def profile_strict_completion_metric(report):
    """Project the official selected SMC; never rebuild its task weights here."""
    if report.get('score_mode') != 'strict' or report.get('attempt_condition') != 'nonlogical_retry_3':
        raise ValueError('Completion requires the official rule-selected SMC report')
    source = report['metrics']['earned']
    known = source['complete'] and source['exact'] is not None
    # Main charts use observed confirmed credit. Exact displays must use that
    # same value, not manufacture uncertainty from outward decimal rounding.
    low = source['confirmed'] if known else source['lower']
    high = low if known else source['upper']
    return dict(exact=low if known else None, confirmed=source['confirmed'], lower=low, upper=high,
                unknown_weight=high-low, coverage=dict(unit='benchmark_subcategory',
                    planned=source['coverage']['planned'], reviewed=source['coverage']['adjudicated']))


def score_mathematical_profile(inputs):
    """Six independently reviewed axes plus unchanged official SMC completion."""
    from .mathematical_profile import ProfileInputs, AXES, BEHAVIOR, VERSION, EDITION, CONDITION
    if not isinstance(inputs, ProfileInputs):
        raise ValueError('Mathematical traits require validated source-bound profile inputs')
    rows = {r['id']:r for r in inputs.review['tasks']}
    zero, four = Fraction(0), Fraction(4)
    weighted, families = {a:[] for a in BEHAVIOR}, {a:{} for a in BEHAVIOR}
    task_scores = []
    for contract in inputs.contracts['tasks']:
        values = {}
        for axis, fraction in contract['axis_weights'].items():
            grade = rows[contract['id']]['axes'][axis]['grade']
            value = (zero, four, None) if grade is None else (Fraction(grade),) * 3
            weight = Fraction(fraction)
            weighted[axis].append((weight, value))
            families[axis].setdefault(contract['family_id'], []).append(value)
            values[axis] = {k:None if v is None else float(v)
                           for k,v in zip(('lower','upper','exact'),value)}
        task_scores.append(dict(id=contract['id'], family_id=contract['family_id'], axes=values))
    metrics = {}
    for axis in AXES:
        if axis == 'completion':
            metrics[axis] = profile_strict_completion_metric(inputs.strict_report)
            continue
        items = weighted[axis]
        denominator = sum((weight for weight, _ in items), zero)
        low = sum((weight * value[0] for weight, value in items), zero) / denominator * 25
        high = sum((weight * value[1] for weight, value in items), zero) / denominator * 25
        metrics[axis] = dict(exact=None if low != high else float(low), confirmed=float(low),
            lower=float(low), upper=float(high), unknown_weight=float(high-low),
            coverage=dict(unit='mathematical_family', planned=35,
                reviewed=sum(all(value[2] is not None for value in variants)
                             for variants in families[axis].values())))
    return dict(schema='math-gauge.mathematical-profile-score/v1', version=VERSION,
        benchmark_version=EDITION, model_id=inputs.review['model_id'], condition=CONDITION,
        metrics=metrics, groups={}, tasks=task_scores,
        reviewer_kind='ai', human_review='pending', formal_comparison_eligible=False,
        new_candidate_calls=0, main_scores_modified=False)


def score_mathematical_profile_revisions(inputs):
    """Blend independently reviewed continuation traits at the original slots.

    The original family/variant/selfcheck weights remain fixed. Initiative is
    copied verbatim and completion projects the adopted official SMC report.
    """
    from .mathematical_profile import AXES, BEHAVIOR
    from .mathematical_profile_revision import (
        RevisionProfileInputs, REVIEWED_AXES, VERSION, EDITION, CONDITION,
    )
    if not isinstance(inputs, RevisionProfileInputs):
        raise ValueError('Continuation traits require validated source-bound profile inputs')
    original = {row['id']:row for row in inputs.base_score['tasks']}
    revised = {row['id']:row for row in inputs.review['tasks']}
    zero, four = Fraction(0), Fraction(4)
    old_weight = Fraction(inputs.policy['original_weight'])
    new_weight = Fraction(inputs.policy['revision_weight'])
    weighted = {axis:[] for axis in REVIEWED_AXES}
    families = {axis:{} for axis in REVIEWED_AXES}
    tasks = []
    for contract in inputs.contracts['tasks']:
        slot = contract['id']
        values = {}
        for axis in (axis for axis in AXES if axis in BEHAVIOR):
            value = original[slot]['axes'][axis]
            low, high = Fraction(str(value['lower'])), Fraction(str(value['upper']))
            if axis in REVIEWED_AXES:
                if slot in revised:
                    grade = revised[slot]['axes'][axis]['grade']
                    revision = (zero, four) if grade is None else (Fraction(grade),) * 2
                    low, high = old_weight * low + new_weight * revision[0], old_weight * high + new_weight * revision[1]
                weight = Fraction(contract['axis_weights'][axis])
                weighted[axis].append((weight, low, high))
                families[axis].setdefault(contract['family_id'], []).append(low == high)
            values[axis] = dict(lower=float(low), upper=float(high), exact=float(low) if low == high else None)
        tasks.append(dict(id=slot, family_id=contract['family_id'], axes=values,
                          continuation_selected=slot in revised))
    metrics = {}
    for axis in AXES:
        if axis == 'completion':
            metrics[axis] = profile_strict_completion_metric(inputs.strict_report)
        elif axis == 'initiative':
            metrics[axis] = deepcopy(inputs.base_profile['metrics'][axis])
        else:
            items = weighted[axis]
            denominator = sum((weight for weight, _, _ in items), zero)
            low = sum((weight * lower for weight, lower, _ in items), zero) / denominator * 25
            high = sum((weight * upper for weight, _, upper in items), zero) / denominator * 25
            metrics[axis] = dict(exact=float(low) if low == high else None, confirmed=float(low),
                lower=float(low), upper=float(high), unknown_weight=float(high-low),
                coverage=dict(unit='mathematical_family', planned=35,
                    reviewed=sum(all(variants) for variants in families[axis].values())))
    reviewed = sum(all(judgment['grade'] is not None for judgment in row['axes'].values())
                   for row in revised.values())
    return dict(schema='math-gauge.mathematical-profile-revision-score/v1', version=VERSION,
        benchmark_version=EDITION, model_id=inputs.review['model_id'], condition=CONDITION,
        metrics=metrics, groups={}, tasks=tasks,
        revision_coverage=dict(selected_tasks=len(revised), reviewed_tasks=reviewed,
                               unknown_tasks=len(revised)-reviewed),
        reviewer_kind='ai', human_review='pending', formal_comparison_eligible=False,
        new_candidate_calls=0, main_scores_modified=False, post_observation=True)


def score_mathematical_profile_baseline_corrections(score, corrections, *, model_id):
    """Apply only the independently accepted first-answer grade corrections."""
    from .mathematical_profile_corrections import BaselineCorrectionInputs, CORRECTED_AXES
    if not isinstance(corrections, BaselineCorrectionInputs):
        raise ValueError('Baseline corrections require their source-bound acceptance')
    result = deepcopy(score)
    selected = corrections.for_model(model_id)
    rows = {row['id']:row for row in result['tasks']}
    for correction in selected:
        for axis, judgment in correction['axes'].items():
            if rows[correction['id']]['axes'][axis]['exact'] != judgment['from']:
                raise ValueError('Baseline correction no longer matches its original grade')
            rows[correction['id']]['axes'][axis] = dict.fromkeys(('lower','upper','exact'), judgment['to'])
    if selected:
        for axis in corrections.corrected_axes:
            low = high = Fraction()
            families = {}
            for contract in corrections.contracts['tasks']:
                value = rows[contract['id']]['axes'][axis]
                weight = Fraction(contract['axis_weights'][axis])
                low += weight * Fraction(str(value['lower'])) * 25
                high += weight * Fraction(str(value['upper'])) * 25
                families.setdefault(contract['family_id'], []).append(value['exact'] is not None)
            result['metrics'][axis] = dict(exact=float(low) if low == high else None,
                confirmed=float(low), lower=float(low), upper=float(high), unknown_weight=float(high-low),
                coverage=dict(unit='mathematical_family',planned=35,reviewed=sum(all(v) for v in families.values())))
    result['baseline_corrections_sha256'] = corrections.sha256
    result.update(schema='math-gauge.mathematical-profile-corrected-baseline-score/v1',
                  version='0.1.0',benchmark_version='1.2.0',source_profile_version='0.4.0')
    return result


def mathematical_profile_axis_delta(before, after):
    """Display signed aggregate changes from the accepted source metrics."""
    return {axis: after[axis]['confirmed'] - metric['confirmed'] for axis, metric in before.items()}


def score_open_research(inputs):
    """Five common open tasks, independently judged at their actual stages."""
    from .open_research import ResearchInputs, VERSION, EDITION, CONDITION, BOUNDARIES, FAMILIES
    if not isinstance(inputs, ResearchInputs):
        raise ValueError('Open research requires authenticated independent source judgments')
    rows = {(r['stage'],r['case_id']):r for r in inputs.review['tasks']}
    selected = {r['case_id'] for r in inputs.materials['revision']}
    original_weight = Fraction(inputs.policy['original_weight'])
    revision_weight = Fraction(inputs.policy['revision_weight'])
    task_scores, totals = [], {'first':[], 'revision':[]}
    for family in inputs.contracts['families']:
        cid, weight = family['case_id'], Fraction(family['weight'])
        grade = rows[('first',cid)]['grade']
        first = (Fraction(0),Fraction(4)) if grade is None else (Fraction(grade),)*2
        revised = first
        if cid in selected:
            new = rows[('revision',cid)]['grade']
            value = (Fraction(0),Fraction(4)) if new is None else (Fraction(new),)*2
            revised = tuple(original_weight*a+revision_weight*b for a,b in zip(first,value))
        for stage,value in [('first',first),('revision',revised)]:
            totals[stage].append((weight,value))
        task_scores.append(dict(case_id=cid,family_id=family['family_id'],
            first=dict(lower=float(first[0]),upper=float(first[1]),exact=float(first[0]) if first[0]==first[1] else None),
            revision=(dict(lower=float(revised[0]),upper=float(revised[1]),
                exact=float(revised[0]) if revised[0]==revised[1] else None)
                if inputs.materials['revision_available'] else None),
            continuation_selected=cid in selected))
    metrics={}
    for stage,items in totals.items():
        if stage=='revision' and not inputs.materials['revision_available']:
            metrics[stage]=None
            continue
        if len(items)!=FAMILIES or sum((w for w,_ in items),Fraction())!=1:
            raise ValueError('Open research must retain its fixed common-family weights')
        low=sum((w*v[0] for w,v in items),Fraction())*25
        high=sum((w*v[1] for w,v in items),Fraction())*25
        metrics[stage]=dict(exact=float(low) if low==high else None,confirmed=float(low),
            lower=float(low),upper=float(high),unknown_weight=float(high-low),
            coverage=dict(unit='open_research_family',planned=FAMILIES,
                          reviewed=sum(v[0]==v[1] for _,v in items)))
    return dict(schema='math-gauge.open-research-score/v1',version=VERSION,
        benchmark_version=EDITION,condition=CONDITION,model_id=inputs.review['model_id'],
        first=metrics['first'],revision=metrics['revision'],tasks=task_scores,**BOUNDARIES)


def score_research_preview(base, base_axes, *, status, review, policy, base_groups=None):
    """Unranked 1.3 composite, with fixed unknown bounds and unchanged legacy modes.

    This separate construct includes invited autonomy/taste. It is deliberately
    never returned under the legacy MC/RMC/SMC score names.
    """
    axes = ('autonomy', 'taste', 'capacity')

    def number(value, maximum=100):
        if type(value) not in (int, float) or not math.isfinite(value) or not 0 <= value <= maximum:
            raise ValueError('Expected a finite score or policy weight')
        return Fraction(str(value))

    def bounds(value, signed=False):
        def read(v):
            if signed and type(v) in (int,float) and math.isfinite(v) and -100 <= v < 0:
                return Fraction(str(v))
            return number(v)
        if value is None:
            return Fraction(-100 if signed else 0), Fraction(100), None
        if isinstance(value, dict):
            lo, hi = read(value['lower']), read(value['upper'])
            exact = None if value['exact'] is None else read(value['exact'])
            if lo > hi or (exact is not None and not lo == hi == exact):
                raise ValueError('Inconsistent score bounds')
            return lo, hi, exact
        point = read(value)
        return point, point, point

    def metric(value):
        lo, hi, exact = value
        return dict(lower=float(lo), upper=float(hi), exact=None if exact is None else float(exact))

    def blend(old, new, weight):
        a, b = bounds(old), bounds(new)
        return metric(((1-weight)*a[0]+weight*b[0], (1-weight)*a[1]+weight*b[1],
                       None if a[2] is None or b[2] is None else (1-weight)*a[2]+weight*b[2]))

    if (policy.get('schema') != 'math-gauge.taste-preview-policy/v1'
            or policy.get('edition') != '1.3.0' or policy.get('rank_eligible') is not False
            or policy.get('status') != 'local-preview-weights-not-ratified'
            or policy.get('strict_item') != 'all-three'
            or policy.get('composite_semantics') != 'independent-overall-view-not-legacy-MC-RMC-SMC'):
        raise ValueError('Not an unratified independent preview policy')
    if status not in {'not-run', 'invalid', 'delivery-failed', 'reviewed', 'review-pending'}:
        raise ValueError('Unknown research delivery state')
    if set(base) != {'MC', 'RMC', 'SMC'}:
        raise ValueError('All three original modes must be retained')
    for value in [*base.values(), *base_axes.values()]:
        bounds(value)
    if (status == 'reviewed') != (review is not None):
        raise ValueError('Only a source-validated review may supply grades')
    if policy['axis_routes'] != dict(autonomy='open_research_autonomy', taste='mathematical_taste',
                                    capacity='open_research_v130'):
        raise ValueError('Autonomy must remain independent of legacy initiative')
    weights = policy['continuous_item_weights']
    if set(weights) != set(axes):
        raise ValueError('Three fixed component weights required')
    weights = {k: number(v, 1) for k, v in weights.items()}
    reserve = number(policy['overall_item_weight'], 1)
    if sum(weights.values()) != 1 or any(v <= 0 for v in weights.values()) or not 0 < reserve < 1:
        raise ValueError('Invalid fixed preview weights')
    group_weights = policy['legacy_group_weights']
    if set(group_weights) != {'written', 'lean', 'research'}:
        raise ValueError('All three legacy groups need fixed weights')
    group_weights = {k: number(v, 1) for k, v in group_weights.items()}
    if sum(group_weights.values()) + reserve != 1 or any(v <= 0 for v in group_weights.values()):
        raise ValueError('Legacy groups plus independent research must total one')
    if base_groups is None:
        base_groups = {mode: dict.fromkeys(group_weights) for mode in base}
    if set(base_groups) != set(base) or any(set(row) != set(group_weights) for row in base_groups.values()):
        raise ValueError('Need original group evidence in each mode, never rescale an old total')
    for mode, row in base_groups.items():
        for value in row.values():
            bounds(value, signed=mode == 'RMC')
    def overall(mode, item):
        portions = [(w, bounds(base_groups[mode][g], signed=mode == 'RMC')) for g, w in group_weights.items()]
        portions.append((reserve, bounds(item)))
        low = max(Fraction(0), sum(w*v[0] for w, v in portions))
        high = max(Fraction(0), sum(w*v[1] for w, v in portions))
        return metric((low, high, low if all(v[2] is not None for _, v in portions) else None))
    values, stricts = dict.fromkeys(axes), dict.fromkeys(axes)
    if review is not None:
        if set(review) != set(axes):
            raise ValueError('Three separately reviewed axes required')
        for key, row in review.items():
            bounds(row['score'])
            if row['strict'] is not None and type(row['strict']) is not bool:
                raise ValueError('Strict gate must be boolean or unknown')
            values[key], stricts[key] = row['score'], row['strict']
    strict = (0 if False in stricts.values() else
              100 if all(v is True for v in stricts.values()) else None)
    lo = sum(weights[k]*bounds(values[k])[0] for k in axes)
    hi = sum(weights[k]*bounds(values[k])[1] for k in axes)
    item = metric((lo, hi, lo if all(values[k] is not None for k in axes) else None))
    if status == 'delivery-failed':
        # Operational loss is explicit. Missing process evidence remains unknown.
        item, strict = metric((Fraction(0), Fraction(0), Fraction(0))), 0
    composites = {key: overall(key, item) for key in base}
    strict_overall = overall('SMC', strict)
    def confirmed(mode, addition):
        total = sum(w*(Fraction(str(v.get('confirmed', 0))) if isinstance(v, dict) and v.get('exact') is None else (bounds(v, signed=mode == 'RMC')[2] or Fraction(0)))
                    for g,w in group_weights.items() for v in [base_groups[mode][g]])
        return float(max(Fraction(0),total + reserve*Fraction(str(addition))))
    item_confirmed = float(weighted) if (weighted := item['exact']) is not None else float(lo)
    confirmed_scores = {mode: confirmed(mode, item_confirmed) for mode in base}
    strict_confirmed = confirmed('SMC', strict or 0)
    abilities = {}
    for source, target in [('autonomy', 'open_research_autonomy'), ('taste', 'mathematical_taste')]:
        denominator = deepcopy(policy['new_axis_denominators'][target])
        abilities[target] = dict(**metric(bounds(values[source])), denominator=denominator,
            observed=denominator['planned'] if values[source] is not None else 0,
            comparable=values[source] is not None)
    for target, route in policy['existing_axis_item_weights'].items():
        if target not in {'discernment_v130', 'open_research_v130'}:
            raise ValueError('Legacy axes must not be silently overwritten')
        source, old = route['item'], route['base']
        if source not in axes or old not in {'discernment', 'open_research'}:
            raise ValueError('Invalid explicit profile route')
        weight = number(route['weight'], 1)
        if not 0 < weight < 1:
            raise ValueError('Invalid profile weight')
        abilities[target] = dict(**blend(base_axes.get(old), values[source], weight),
            base_axis=old, item_axis=source, item_weight=float(weight),
            denominator=dict(base_weight=float(1-weight), item_weight=float(weight),
                             item_planned=1, unit='fixed_weighted_opportunities'),
            item_observed=int(values[source] is not None),
            base_coverage=deepcopy(base_axes.get(old, {}).get('coverage'))
                if isinstance(base_axes.get(old), dict) else None)
    abilities['completion_v130'] = dict(**strict_overall, source='same-v130-strict-overall',
                                        additional_projection_weight=0)
    return dict(schema='math-gauge.research-overall-preview/v1', edition='1.3.0',
        status=status, category=deepcopy(policy['category']), rank_eligible=False, weights_ratified=False,
        legacy_scores=deepcopy(base), legacy_abilities=deepcopy(base_axes),
        legacy_groups=deepcopy(base_groups), group_weights={k: float(v) for k, v in group_weights.items()},
        subscores=values, strict_verdicts=stricts, item_composite=item, item_strict=strict,
        composite_by_base=composites, confirmed_by_base=confirmed_scores, strict_confirmed=strict_confirmed,
        strict_overall=strict_overall, abilities=abilities,
        coverage=dict(unit='three_round_research_task', planned=1,
                      reviewed=int(all(v is not None for v in values.values())),
                      components_planned=3, components_reviewed=sum(v is not None for v in values.values())),
        comparable_preview=(status == 'reviewed' and all(v['exact'] is not None for v in composites.values())
                            and strict_overall['exact'] is not None))


def research_preview_contributions(contributions, original_policy, preview_policy):
    """Reweight existing point contributions within their original category ratios."""
    result = deepcopy(contributions)
    for group in original_policy['groups']:
        ratio = (100 * Fraction(str(preview_policy['legacy_group_weights'][group['id']]))
                 / Fraction(str(group['weight'])))
        for key in group['children']:
            if key not in result:
                continue
            for field in ('exact', 'lower', 'upper', 'confirmed'):
                if result[key].get(field) is not None:
                    result[key][field] = float(Fraction(str(result[key][field])) * ratio)
    return result


def score_profile_structure(inputs):
    """Fixed task-opportunity grades for two independent current-edition traits."""
    from .profile_structure import ProfileStructureInputs, AXES, VERSION, EDITION, CONDITION, independent_case
    if not isinstance(inputs, ProfileStructureInputs):
        raise ValueError('Structural profiles require authenticated independent source judgments')
    extra = independent_case(inputs.contracts)
    canonical = lambda cid: extra if cid == 'independent-research' else cid
    rows = {(r['axis'], canonical(r['case_id']), r['stage']): r for r in inputs.review['rows']}
    available = inputs.materials['revision_available']
    original_weight = Fraction(inputs.policy['revision']['original_weight'])
    revision_weight = Fraction(inputs.policy['revision']['revision_weight'])

    def value(axis, cid, stage):
        row = rows.get((axis, cid, stage))
        grade = row['grade'] if row is not None else None
        return _interval(None) if grade is None else (Fraction(grade, 4),) * 3

    def staged(axis, cid):
        if cid == extra:
            result = value(axis, cid, 'independent')
            return result, result
        first = value(axis, cid, 'first')
        if cid not in inputs.revision_eligible:
            return first, first
        if not available:
            return first, _interval(None)
        if (axis, cid, 'revision') in rows:
            revised = _average([first, value(axis, cid, 'revision')], [original_weight, revision_weight])
            return first, revised
        return first, first

    values = {axis: {} for axis in AXES}
    for binding in inputs.contracts['depth']['task_bindings']:
        cid = binding['case_id']
        values['depth'][cid] = staged('depth', cid)
    for opportunity in inputs.contracts['open_research']['opportunities']:
        cid = opportunity['case_id']
        values['open_research'][cid] = staged('open_research', cid)
    metrics = {stage: {} for stage in ('first', 'revision')}
    private_tasks = {axis: {} for axis in AXES}
    for index, stage in enumerate(('first', 'revision')):
        for axis in AXES:
            groups = []
            if axis == 'depth':
                for family in inputs.contracts['depth']['families']:
                    interval = _average([values[axis][cid][index] for cid in family['case_ids']])
                    groups.append((family['weight'], interval))
            else:
                groups = [(item['opportunity_factor'], values[axis][item['case_id']][index])
                          for item in inputs.contracts[axis]['opportunities']]
            denominator = sum(weight for weight, _ in groups)
            if denominator != inputs.policy['weights'][axis]:
                raise ValueError('Structural profile lost its fixed opportunity denominator')
            low, high, exact = _average([v for _, v in groups], [w for w, _ in groups])
            numeric = _percent(exact)
            metrics[stage][axis] = dict(lower=_bound(low, lower=True) if numeric is None else numeric,
                upper=_bound(high, lower=False) if numeric is None else numeric, exact=numeric,
                confirmed=_percent(low), unknown_weight=_percent(high-low),
                coverage=dict(unit='depth_family' if axis == 'depth' else 'open_research_opportunity',
                    planned=len(groups), reviewed=sum(v[2] is not None for _, v in groups),
                    weight_planned=denominator, weight_reviewed=sum(w for w, v in groups if v[2] is not None)))
            private_tasks[axis][stage] = {cid: dict(zip(('lower', 'upper', 'exact'),
                [None if part is None else _percent(part) for part in pair[index]]))
                for cid, pair in values[axis].items()}
    revisions = [r for r in inputs.review['rows'] if r['stage'] == 'revision']
    reviewed = sum(r['grade'] is not None for r in revisions)
    delivery = next(r for r in inputs.materials['rows'] if r['stage'] == 'independent')
    return dict(schema='math-gauge.profile-structure-score/v1', version=VERSION, edition=EDITION,
        model_id=inputs.review['model_id'], condition=CONDITION, **metrics, tasks=private_tasks,
        revision_coverage=dict(status='adopted' if available else 'not-adopted', selected=len(revisions),
                               reviewed=reviewed, unknown=len(revisions)-reviewed),
        independent_delivery=dict(source_status=delivery['source_status'], classification=delivery['classification'],
            planned_rounds=3, last_round_selected=bool(delivery['evidence_source_ids'])))
