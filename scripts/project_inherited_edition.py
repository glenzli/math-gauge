"""Register an assessment that starts from an existing public score snapshot."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re

from scripts.results_publication import DisplayAssets, atomic_write, digest


CONFIG = re.compile(r'(<script\b[^>]*\bid="edition-config"[^>]*>)([\s\S]*?)(</script>)')
REGISTRATION = re.compile(r'window\.MGEditionData\("([a-f0-9]{64})",([\s\S]+)\);\s*\Z')
LOADER = re.compile(r'(<script defer src=")[^"\n]*edition-loader\.[a-f0-9]+\.js("></script>)')


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + '\n').encode()


def reference(path, raw):
    return {'path': path, 'bytes': len(raw), 'sha256': digest(raw)}


def project(root, policy_path):
    site = root / 'site'
    policy_bytes = policy_path.read_bytes()
    policy = json.loads(policy_bytes)
    version = policy['edition']
    source = policy['score_source_edition']
    if (policy['schema'] != 'math-gauge.assessment-execution-policy/v1'
            or version == source
            or any(not re.fullmatch(r'\d+\.\d+\.\d+', label) for label in (version, source))):
        raise ValueError('Invalid inherited assessment identity')

    catalog = json.loads((site / 'editions.json').read_bytes())
    if catalog['latest'] not in (source, version):
        raise ValueError('The selected baseline is not the current assessment')
    source_entry, = (entry for entry in catalog['editions'] if entry['version'] == source)
    source_directory = site / 'data' / 'editions' / source
    board = json.loads((source_directory / 'index.json').read_bytes())
    model_ids = [model['id'] for model in board['data']['models']]
    if (source_entry['data'] != f'data/editions/{source}/index.json'
            or len(set(model_ids)) != len(model_ids)
            or any(not re.fullmatch(r'[a-z0-9][a-z0-9.-]*', model_id) for model_id in model_ids)):
        raise ValueError('Invalid baseline catalog or model cohort')

    pages = ['index.html', *(f'models/{model_id}/index.html' for model_id in model_ids)]
    files = {}
    assets = DisplayAssets(files)
    loader = assets.add('assets/edition-loader.js', (root / 'scripts/templates/edition-loader.js').read_bytes())
    guide = assets.add('assets/edition-notes.js', (root / 'scripts/templates/edition-notes.js').read_bytes())
    sources = {}

    for page in pages:
        path = site / page
        document = path.read_text()
        matched = CONFIG.search(document)
        if matched is None:
            raise ValueError(f'Missing edition configuration for {page}')
        config = json.loads(matched[2])
        original = config['versions'][source]
        data_path = source_directory / Path(page).with_suffix('.json')
        data_bytes = data_path.read_bytes()
        envelope = json.loads(data_bytes)
        asset_path = (path.parent / original['payload']).resolve()
        asset_relative = asset_path.relative_to(site.resolve()).as_posix()
        registered_bytes = asset_path.read_bytes()
        registered = REGISTRATION.fullmatch(registered_bytes.decode())
        if (config['page'] != page or config['latest'] not in (source, version) or 'source' in original
                or envelope['page'] != page or envelope['edition'] != source
                or envelope['data']['benchmark_version'] != source
                or original['key'] != digest(data_bytes.removesuffix(b'\n'))
                or registered is None or registered[1] != original['key'] or json.loads(registered[2]) != envelope):
            raise ValueError(f'Baseline page and registration differ for {page}')
        for name, raw in ((data_path.relative_to(site).as_posix(), data_bytes), (asset_relative, registered_bytes)):
            sources[name] = reference(name, raw)

        alias = dict(original, source=source, label={'zh': version, 'en': version}, status={'zh': '', 'en': ''})
        previous = config['versions'].get(version)
        if previous is not None and any(previous.get(field) != alias[field] for field in ('source', 'key', 'payload')):
            raise ValueError(f'{page} already has a different {version} projection')
        config['versions'][version] = alias
        config['latest'] = version
        if page == 'index.html':
            notes, = [script for script in config['scripts'] if Path(script).name.startswith('edition-notes.')]
            config['scripts'][config['scripts'].index(notes)] = guide
        document = CONFIG.sub(lambda match: match[1] + json.dumps(config, ensure_ascii=False, separators=(',', ':')) + match[3],
                              document, count=1)
        document, replacements = LOADER.subn(lambda match: match[1] + assets.relative(page, loader) + match[2], document)
        if replacements != 1:
            raise ValueError(f'Expected one edition loader in {page}')
        files[page] = document.encode()

    archive = site / 'versions' / source
    for path in [archive / 'data.json', *sorted((archive / 'downloads').glob('*.json'))]:
        name = path.relative_to(site).as_posix()
        sources[name] = reference(name, path.read_bytes())
    for model_id in model_ids:
        for mode in ('', '-capability', '-strict'):
            for attempt in ('', '-retry'):
                name = f'versions/{source}/downloads/{model_id}-combined{mode}{attempt}.json'
                if name not in sources:
                    raise ValueError(f'Missing baseline score download {name}')

    policy_target = f'versions/{version}/execution-policy.json'
    manifest = f'versions/{version}/baseline.json'
    files[policy_target] = policy_bytes
    files[manifest] = json_bytes({
        'schema': 'math-gauge.inherited-assessment-baseline/v1',
        'edition': version,
        'score_source_edition': source,
        'models': model_ids,
        'initial_retest_adoptions': [],
        'policy': reference(policy_target, policy_bytes),
        'score_sources': [sources[name] for name in sorted(sources)],
    })
    new_entry = dict(version=version, kind='inherited_configurations', data=source_entry['data'],
                     score_source_edition=source, baseline=manifest, execution_policy=policy_target)
    if any(entry['version'] == version and entry != new_entry for entry in catalog['editions']):
        raise ValueError(f'{version} already has a different catalog entry')
    catalog['latest'] = version
    catalog['editions'] = [new_entry, *(entry for entry in catalog['editions'] if entry['version'] != version)]
    files['editions.json'] = json_bytes(catalog)
    return files


def main():
    root = Path(__file__).resolve().parents[1]
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--policy', type=Path, default=root / 'protocol/execution-policy-v1.4.1.json')
    parser.add_argument('--check', action='store_true', help='Verify the assembled site without writing')
    args = parser.parse_args()
    files = project(root, args.policy)
    site = root / 'site'
    if args.check:
        differences = [name for name, raw in files.items() if not (site / name).is_file()
                       or (site / name).read_bytes() != raw]
        if differences:
            parser.exit(1, 'Inherited assessment files differ: ' + ', '.join(differences) + '\n')
    else:
        for name in sorted(files, key=lambda name: (name == 'index.html', name.endswith('.html'), name)):
            atomic_write(site / name, files[name])
    print(f'{len(files)} inherited assessment files {"verified" if args.check else "assembled"}')


if __name__ == '__main__':
    main()
