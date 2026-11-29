#!/usr/bin/env python3
"""Explicit private/local preparation and separately authorized Sol execution."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from math_gauge import local_edition as local


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--registration', type=Path, required=True)
    parser.add_argument('--public-root', type=Path, required=True)
    parser.add_argument('--private-root', type=Path, required=True)
    commands = parser.add_subparsers(dest='action', required=True)
    commands.add_parser('check')
    for name in ('fixture-sol','prepare-sol','run-sol','sol-status'):
        native=commands.add_parser(name)
        if name in {'fixture-sol','prepare-sol'}:
            native.add_argument('--native-root',type=Path,required=True)
            native.add_argument('--admission',type=Path,required=True)
    build = commands.add_parser('build')
    build.add_argument('--output', type=Path, required=True)
    materialize = commands.add_parser('materialize')
    materialize.add_argument('--output', type=Path, required=True)
    export = commands.add_parser('export')
    export.add_argument('--materialized', type=Path, required=True)
    export.add_argument('--output', type=Path, required=True)
    export.add_argument('--timing', required=True)
    seal = commands.add_parser('seal-fixture')
    seal.add_argument('--case', required=True)
    seal.add_argument('--answer', type=Path, required=True)
    seal.add_argument('--output', type=Path, required=True)
    seal.add_argument('--timing', required=True)
    seal.add_argument('--outcome', default='normal-final')
    seal.add_argument('--elapsed', type=float, default=0)
    for name in ('review-template', 'check-review'):
        p = commands.add_parser(name)
        p.add_argument('--seal', type=Path, required=True)
        p.add_argument('--review', type=Path, required=True)
    args = parser.parse_args(argv)
    roots = dict(public=args.public_root.resolve(), private=args.private_root.resolve())
    # Never write private state or display artifacts into the public checkout.
    for key in ('output', 'review'):
        path = getattr(args, key, None)
        if path is not None:
            local.need(not path.resolve().is_relative_to(roots['public']), 'Private output cannot enter public repository')
    reg, sha = local.load(args.registration, roots)
    if args.action == 'check':
        source=local.parse(local.source(roots,reg['source_registration'])) if reg['schema']==local.SCORED_SCHEMA else reg
        result = dict(valid=True, edition=reg['edition'], registration_sha256=sha,
                      selected=len(source['cases']), candidate_calls=0)
    elif args.action in {'fixture-sol','prepare-sol','run-sol','sol-status'}:
        from scripts import run_local_edition_batch as native
        if args.action=='fixture-sol':result=native.fixture(args.registration,roots,args.native_root,args.admission)
        elif args.action=='prepare-sol':result=native.prepare(args.registration,roots,args.native_root,args.admission)
        elif args.action=='run-sol':result=native.run(args.registration,roots)
        else:
            path=roots['private']/reg['review_directory']/'status.json'
            result=local.parse(path.read_bytes()) if path.exists() else dict(status='prepared-not-started')
    elif args.action == 'build':
        result = local.build(reg, roots, args.output)
    elif args.action == 'materialize':
        result = dict(path=str(local.materialize(reg, roots, args.output)), candidate_calls=0)
    elif args.action == 'export':
        result = local.export(reg, roots, args.materialized, args.output, timing=args.timing)
    elif args.action == 'seal-fixture':
        result = local.seal_fixture(reg, sha, roots, args.case, args.answer, args.output,
            timing=args.timing, outcome=args.outcome, elapsed_seconds=args.elapsed)
    elif args.action == 'review-template':
        local.need(not args.review.exists(), 'Review already exists')
        result = local.review_template(reg, sha, args.seal)
        args.review.write_bytes(local.encoded(result))
    else:
        result = local.check_review(reg, sha, roots, args.seal, local.parse(args.review.read_bytes()))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
