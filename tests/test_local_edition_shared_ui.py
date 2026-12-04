"""The private opt-in adds data to the retained UI, without a second skin."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import uuid

from math_gauge import local_edition as local
from math_gauge import local_edition_execution as execution
from math_gauge.scoring import local_open_display_policy, score_local_open_proof_edition
from scripts import results_local_edition as ui

ROOT = Path(__file__).resolve().parents[1]


class LocalSharedUiTests(unittest.TestCase):
    def setUp(self):
        self.baseline = json.loads((ROOT / 'site/versions/1.3.0/data.json').read_bytes())
        self.marker = 'private-fixture-' + uuid.uuid4().hex
        unknown = dict(lower=90, upper=100, exact=None, confirmed=90, complete=False,
            coverage=dict(planned=12, adjudicated=10, unknown=2))
        known = dict(lower=100, upper=100, exact=100, confirmed=100, complete=True,
            coverage=dict(planned=1, adjudicated=1, unknown=0))
        modes = {mode: dict(overall=deepcopy(unknown), common_written=deepcopy(known),
            category_metrics={g['id']: deepcopy(unknown if g['id'] == 'written' else known)
                for g in self.baseline['policy']['groups']},
            category_contributions={g['id']: deepcopy(unknown if g['id'] == 'written' else known)
                for g in self.baseline['policy']['groups']}, ordinary_contribution=deepcopy(unknown))
            for mode in local.MODES}
        self.view = dict(edition='1.4.0', source_edition='1.3.0',
            counts=dict(scored_core=dict(tasks=40, public=23, private=17, families=36, deliveries=45),
                open_problems=dict(tasks=5)), cases=[dict(id='synthetic-open',
                    title='Synthetic open problem', kind='open-problem')],
            evaluator=self.marker, open_problem_denominator=5,
            models=[dict(id=m['id'], modes=deepcopy(modes), ordinary_coverage=dict(new_unknown=2),
                open_problems={key: {'synthetic-open': dict(progress=None, core='unreviewed', delivery=None)}
                    for key in ('primary-3h', 'long-6h')}) for m in self.baseline['models']])

    def test_unknowns_and_zero_weight_branch_use_retained_components(self):
        before = deepcopy(self.baseline)
        data = ui.project_data(self.baseline, self.view)
        self.assertEqual(self.baseline, before)
        self.assertEqual(data['benchmark_version'], '1.4.0')
        self.assertEqual(data['ui_base_edition'], '1.3.0')
        self.assertEqual(data['policy'], before['policy'])
        self.assertEqual(data['mathematical_profile'], before['mathematical_profile'])
        self.assertEqual(data['independent_research_abilities'], before['independent_research_abilities'])
        self.assertNotIn(self.marker, json.dumps(data))
        self.assertNotIn('open_problems', [g['id'] for g in data['policy']['groups']])
        for model in data['models']:
            self.assertFalse(model['ranking_complete'])
            self.assertTrue(all(value is None for value in model['ranking_values'].values()))
            self.assertIsNone(model['retry']['combined']['metrics']['earned']['exact'])
        for modes in data['chart_scenes']['chart-groups']['bars'].values():
            self.assertTrue(all(v['value'] is None and v['width'] == 0 for v in modes.values()))
        written = data['category_leaderboards'][0]
        self.assertTrue(all(r['rank'] is None and r['value'] is None for r in written['views']['strict']))

    def test_build_reuses_the_same_index_css_and_historical_payloads(self):
        with tempfile.TemporaryDirectory() as temp:
            private = Path(temp)
            roots = dict(public=ROOT, private=private)
            dest = private / 'preview'
            with patch.object(local, 'project', return_value=self.view):
                ui.build(dict(replacements={'synthetic-old': 'synthetic-new'}), roots, dest)
            old_shell = (ROOT / 'site/index.html').read_text()
            shell = (dest / 'index.html').read_text()
            original = json.loads(ui.CONFIG.search(old_shell)[2])
            config = json.loads(ui.CONFIG.search(shell)[2])
            self.assertEqual(config['latest'], '1.4.0')
            self.assertEqual(list(config['versions']), ['1.4.0', '1.3.0', '1.2.0', '1.1.0', '1.0.0'])
            for edition, entry in original['versions'].items():
                if edition == config['latest']:
                    self.assertNotEqual(entry['key'], config['versions'][edition]['key'])
                    continue
                later_edition = tuple(map(int, edition.split('.'))) > (1, 4, 0)
                if later_edition or entry.get('source') == config['latest']:
                    self.assertNotIn(edition, config['versions'])
                    continue
                self.assertEqual(entry, config['versions'][edition])
                self.assertEqual((dest / entry['payload']).read_bytes(), (ROOT / 'site' / entry['payload']).read_bytes())
            import re
            self.assertEqual(re.findall(r'<link[^>]+stylesheet[^>]+>', old_shell),
                re.findall(r'<link[^>]+stylesheet[^>]+>', shell))
            self.assertNotIn('<style>body{font:', shell)
            for path in [dest / 'data.json', *dest.glob('versions/1.4.0/downloads/*.json')]:
                self.assertNotIn(self.marker.encode(), path.read_bytes())
            self.assertEqual(sum('local-edition-preview.' in script for script in config['scripts']), 1)
            self.assertEqual(json.loads((ROOT / 'site/data/editions/1.3.0/index.json').read_bytes())['edition'], '1.3.0')

    def test_scored_branch_ranks_known_zero_before_unknown_and_keeps_new_models_component_only(self):
        view=deepcopy(self.view)
        view.update(open_problem_weight=10,pending_score_modes=['MC','RMC'],
            display_policy=local_open_display_policy(self.baseline['policy'],execution.POLICY),
            completion_axis='official-overall-SMC')
        known=dict(lower=100,upper=100,exact=100,confirmed=100,complete=True,
            coverage=dict(planned=1,adjudicated=1,unknown=0))
        base=dict(overall=deepcopy(known),
            category_metrics={g['id']:deepcopy(known) for g in self.baseline['policy']['groups']},
            category_contributions={g['id']:dict(known,lower=g['weight'],upper=g['weight'],
                exact=g['weight'],confirmed=g['weight']) for g in self.baseline['policy']['groups']},
            ordinary_contribution=deepcopy(known),common_written=deepcopy(known),rank_eligible=True)
        states=['verified-complete-normal-final','verified-incomplete','unmeasured','pending']
        for index,row in enumerate(view['models']):
            row['modes']={abbreviation:score_local_open_proof_edition(base,mode=mode,
                open_states=[states[min(index,3)]]*5,policy=execution.POLICY)
                for abbreviation,mode in local.MODES.items()}
        view['open_only_models']=[dict(id='synthetic-new-sol',label='Synthetic new Sol',
            score_modes={a:deepcopy(view['models'][2]['modes'][a]['category_metrics']['open_problems'])
                for a in local.MODES},open_problems={})]
        data=ui.project_data(self.baseline,view)
        board=next(b for b in data['category_leaderboards'] if b['id']=='open_problems')
        self.assertEqual([(r['model_id'],r['value']) for r in board['views']['strict'][:2]],
            [(view['models'][0]['id'],100),(view['models'][1]['id'],0)])
        self.assertTrue(all(r['rank'] is None and r['value'] is None for r in board['views']['strict'][2:]))
        self.assertTrue(all(r.get('state')=='policy-pending' for r in board['views']['partial']))
        self.assertEqual(len(data['models']),len(self.baseline['models']))
        new=data['local_open_models'][0]
        self.assertTrue(new['local_component_only'])
        self.assertEqual(set(new['retry']['combined']['metrics']),{'open_problems'})
        self.assertNotIn(self.marker,json.dumps(data))


if __name__ == '__main__':
    unittest.main()
