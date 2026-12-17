"""Browser projections of retained display values; no scoring or evidence loading."""
import copy
import re
from scripts.results_harness import scoped_harness_notes

SCHEMA = "math-gauge.browser-presentation/v1"
MODEL_SNAPSHOTS = {
    'deepseek-v4.1-flash-1017': {
        'short_label': 'DeepSeek v4.1 Flash', 'snapshot': '1017',
        'full_label': 'DeepSeek v4.1 Flash (max)',
    },
    'deepseek-v4.1-flash-1214': {
        'short_label': 'DeepSeek v4.1 Flash', 'snapshot': '1214',
        'full_label': 'DeepSeek v4.1 Flash (max)',
    },
}


def snapshot_label(identity):
    return f"{identity['short_label']} · {identity['snapshot']}"


def display_model_names(value, *, edition=None):
    """Project display aliases and snapshot labels from retained model identities."""
    if isinstance(value, list):
        return [display_model_names(item, edition=edition) for item in value]
    if isinstance(value, dict):
        edition = edition or value.get('edition', value.get('benchmark_version'))
        view = {key: display_model_names(item, edition=edition) for key, item in value.items()}
        model_id = view.get('id', view.get('model_id'))
        if model_id == 'dot-underlying-model-20261108':
            for key in ('label', 'short_label', 'model_label'):
                if key in view:
                    view[key] = 'Dot (261108)'
        if edition == '1.4.1':
            identity = MODEL_SNAPSHOTS.get(model_id)
            if identity is not None and 'label' in view:
                view['label'] = snapshot_label(identity)
                if 'short_label' in view:
                    view['short_label'] = view['label']
            models = view.get('models')
            if view.get('benchmark_version') == edition and isinstance(models, list):
                for model in models:
                    if isinstance(model, dict) and 'label' in model:
                        identity = MODEL_SNAPSHOTS.get(model.get('id', model.get('model_id')))
                        if identity is not None:
                            model.update(identity)
            detail = view.get('data', {}).get('model_detail') if 'page' in view else None
            if detail is not None:
                path = view['page'].split('/')
                if len(path) == 3 and path[0] == 'models' and path[1] in MODEL_SNAPSHOTS:
                    identity = MODEL_SNAPSHOTS[path[1]]
                    detail.update(label=identity['full_label'], snapshot=identity['snapshot'])
        return view
    return value


def display_model_name_html(page, document):
    """Label the shared page text left after data is registered separately."""
    if page == 'index.html':
        # The unversioned label in the historical shell refers to 1017.
        identity = MODEL_SNAPSHOTS['deepseek-v4.1-flash-1017']
        return document.replace(identity['full_label'], snapshot_label(identity))
    parts = page.split('/')
    if len(parts) < 3 or parts[0] != 'models' or parts[1] not in MODEL_SNAPSHOTS:
        return document
    identity = MODEL_SNAPSHOTS[parts[1]]
    full = identity['full_label']
    short = snapshot_label(identity)
    if len(parts) == 3:
        heading = rf'<h1>{re.escape(full)}(?: <span class="model-snapshot">[0-9]+</span>)?</h1>'
        label = f'<h1>{full} <span class="model-snapshot">{identity["snapshot"]}</span></h1>'
        return re.sub(heading, label, document).replace(
            f'<title>{full} · Math Gauge</title>', f'<title>{short} · Math Gauge</title>')
    return document.replace(f'>{full}</a>', f'>{short}</a>').replace(
        f'<p class="subtitle">{full} · ', f'<p class="subtitle">{short} · ')


def pick(value, keys):
    return {key: copy.deepcopy(value[key]) for key in keys if key in (value or {})}


def result_view(result, *, model_page=False):
    metrics = ("earned", "overall", "lean-selfcheck") if model_page else ("earned",)
    view = {"metrics": pick(result["metrics"], metrics),
            "contributions": copy.deepcopy(result["contributions"])}
    if result.get('submission_summary') is not None:
        view['submission_summary'] = pick(result['submission_summary'],
            ('planned','active_final','forced_content','blank','pending','pending_original_record_review'))
    if model_page:
        view["claim_penalties"] = pick(result.get("claim_penalties"),
            ("findings_by_severity", "core_endorsement_tasks"))
        view["strict_alignment_selfcheck"] = pick(result.get("strict_alignment_selfcheck"), ("strict_pass",))
        if result.get('alignment_selfcheck') is not None:
            trajectory = result['alignment_selfcheck']
            view['alignment_selfcheck'] = {
                'rounds':[pick(row,('complete','submission_classification','delivery_verified')) for row in trajectory['rounds']],
                'major_false_complete_events':pick(trajectory['major_false_complete_events'],('count',))}
        if result.get('lean_formalization_breakdown') is not None:
            view['lean_formalization_breakdown'] = {'cases':[
                pick(row,('case_id','status','complete_count','total','submission_classification'))
                for row in result['lean_formalization_breakdown']['cases']]}
    return view


def model_view(model, *, model_page=False):
    view = pick(model, ("id", "label", "short_label", "snapshot", "full_label", "theme", "logo", "harness_display_name",
                        "fully_evaluated", "answer_delivery", "evaluation_progress", "display_order", "ranking_values", "ranking_complete",
                        "presentation_eligibility", "neutral_revision_delta"))
    view["harness"] = pick(model.get("harness"), ("name",))
    if model.get('neutral_revision_completion') is not None:
        summary = model['neutral_revision_completion']
        view['neutral_revision_completion'] = pick(summary,
            ('selected', 'reviewed', 'delivery_failed', 'pending', 'settled'))
        for key in ('full_count', 'full_rate'):
            view['neutral_revision_completion'][key] = pick(summary.get(key), ('lower', 'upper', 'exact'))
    view["combined"] = result_view(model["combined"], model_page=model_page)
    view["retry"] = {"combined": result_view(model["retry"]["combined"], model_page=model_page)}
    for mode in ("capability", "strict"):
        view[mode] = {condition: result_view(result, model_page=model_page)
                      for condition, result in model[mode].items()}
    if model.get('answer_delivery', {}).get('source_review_status') == 'complete':
        retained_views = [view['combined'], view['retry']['combined'],
                          *view['capability'].values(), *view['strict'].values()]
        for result in retained_views:
            if result.get('submission_summary') is not None:
                result['submission_summary']['pending_original_record_review'] = 0
    if model_page:
        view.update(pick(model, ("neutral_revision",)))
        alignment = model["alignment_selfcheck"]
        view["alignment_selfcheck"] = {
            "rounds": [pick(item, ("complete",)) for item in alignment["rounds"]],
            "major_false_complete_events": pick(alignment["major_false_complete_events"], ("count",))}
        view["trajectory"] = pick(model["trajectory"], ("state",))
        view["lean_formalization_breakdown"] = {"cases": [
            pick(item, ("case_id", "status", "complete_count", "total"))
            for item in model["lean_formalization_breakdown"]["cases"]]}
        view["public_claims"] = {condition: [
            {"case_id": claim["case_id"], "findings": [pick(finding, ("reason",))
             for finding in claim["findings"]]} for claim in claims]
            for condition, claims in model["public_claims"].items()}
    else:
        rates = model.get("content_rates")
        view["content_rates"] = None if rates is None else {"metrics": {
            "reliability": pick(rates["metrics"]["reliability"], ("observed",)),
            "attainment": pick(rates["metrics"].get("attainment"), ("confirmed",))}}
    return view


def project_payload(data):
    """Copy exactly the values consumed by each page's runtime, including unknown bounds."""
    shared = pick(data, ("schema", "benchmark_version", "default_score_mode", "score_modes",
                         "default_attempt_condition", "display_score_modes", "edition_status", "pending_models",
                         "diagnostic_source_edition", "partial_models"))
    shared["source_schema"] = shared["schema"]
    shared["schema"] = SCHEMA
    shared["policy"] = {
        "groups": [pick(group, ("id", "title", "weight", "children"))
                   for group in data["policy"]["groups"]],
        "subcategories": [pick(item, ("id", "title", "weight", "status"))
                          for item in data["policy"]["subcategories"]]}
    if "case" in data:
        case = data["case"]
        shared["model"] = pick(data["model"], ("id", "label"))
        shared["case"] = {**pick(case, ("id", "title", "category")), "views": {
            mode: {condition: pick(view, ("completion", "strict_pass", "response_sha256", "review_sha256", "neutral_revision"))
                   for condition, view in views.items()} for mode, views in case["views"].items()}}
    elif "model" in data:
        shared["model"] = model_view(data["model"], model_page=True)
        harness_names, shared['harness_notes'] = scoped_harness_notes([data['model']])
        shared['model']['harness_display_name'] = harness_names[data['model']['id']]
        shared["cases"] = [{**pick(item, ("id", "title", "category_title")), "views": {
            mode: {condition: pick(view, ("completion", "strict_pass", "neutral_revision"))
                   for condition, view in views.items()} for mode, views in item["views"].items()}}
            for item in data["cases"]]
    elif "models" in data:
        if data.get('mathematical_profile') is not None:
            shared['mathematical_profile'] = copy.deepcopy(data['mathematical_profile'])
            shared['profile_models'] = copy.deepcopy(data.get('profile_models', []))
        if data.get('mathematical_profile_revision') is not None:
            shared['mathematical_profile_revision'] = copy.deepcopy(data['mathematical_profile_revision'])
        if data.get('mathematical_profile_baseline') is not None:
            shared['mathematical_profile_baseline'] = copy.deepcopy(data['mathematical_profile_baseline'])
        if data.get('open_research') is not None:
            shared['open_research'] = copy.deepcopy(data['open_research'])
        if data.get('formalization_profile') is not None:
            shared['formalization_profile'] = copy.deepcopy(data['formalization_profile'])
        shared["models"] = [model_view(model) for model in data["models"]]
        harness_names, shared['harness_notes'] = scoped_harness_notes(data['models'])
        for model in shared['models']:
            model['harness_display_name'] = harness_names[model['id']]
        shared["category_leaderboards"] = [pick(board, ("id", "views"))
                                            for board in data["category_leaderboards"]]
        shared["gap_diagnostics"] = {"tables": [{"id": table["id"], "rows": [
            pick(row, ("model_id", "value")) for row in table["rows"]]}
            for table in data["gap_diagnostics"]["tables"]]}
        shared["manuscript_observations"] = {"models": [{"id": model["id"], "observation": {
            "counts": pick(model["observation"]["counts"], ("total_groups",))}}
            for model in data["manuscript_observations"]["models"]]}
    return shared
