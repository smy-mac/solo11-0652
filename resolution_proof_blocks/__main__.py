import argparse
import json
import sys

from .core import Error
from .handoff import Candidate, HandoffRequest, HandoffError, execute_handoff
from .transport import execute


def build_parser():
    parser = argparse.ArgumentParser(description='RPB1 resolution certificates')
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('encode', 'decode', 'verify', 'slice'):
        command = commands.add_parser(name)
        command.add_argument('input')
        if name == 'slice':
            command.add_argument('id', type=int)
        if name != 'verify':
            command.add_argument('-o', required=True)
    handoff = commands.add_parser(
        'handoff',
        help='merge a main certificate with temporary-axiom redemption candidates')
    handoff.add_argument('main', help='main RPB1 certificate whose final is an empty clause')
    handoff.add_argument('-o', '--output', required=True, help='published single RPB1 archive')
    handoff.add_argument('--cap', type=int, required=True,
                         help='archive byte limit for the published file (inclusive)')
    handoff.add_argument('--temp', action='append', type=int, default=[], metavar='AXIOM_ID',
                         help='marked temporary axiom ID in the main certificate (repeat, <= 6)')
    handoff.add_argument('--candidate', action='append', nargs=3, default=[],
                         metavar=('TEMP_ID', 'SUPPLEMENT_RPB1', 'DERIVED_ID'),
                         help='redemption candidate: temp ID, supplement file, derived step ID '
                              '(repeat; <= 3 per temp)')
    return parser


def handoff_request_from_args(args):
    candidates = {}
    for raw in args.candidate:
        temp_text, file_path, derived_text = raw
        try:
            temp_id = int(temp_text)
            derived_id = int(derived_text)
        except ValueError:
            raise HandoffError('request',
                               f'candidate IDs must be integers, got {temp_text!r}/{derived_text!r}')
        if temp_id not in args.temp:
            raise HandoffError('request',
                               f'candidate references temp axiom {temp_id} which was not marked '
                               f'with --temp')
        candidates.setdefault(temp_id, []).append(Candidate(file_path, derived_id))
    candidates = {temp: tuple(entries) for temp, entries in candidates.items()}
    return HandoffRequest(main=args.main, output=args.output, cap=args.cap,
                          temps=tuple(args.temp), candidates=candidates)


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == 'handoff':
            request = handoff_request_from_args(args)
            result = execute_handoff(request)
        else:
            result = execute(args.command, args.input, getattr(args, 'o', None),
                              getattr(args, 'id', None))
    except (Error, OSError) as exc:
        print(str(exc) if isinstance(exc, Error) else f'io: {exc}', file=sys.stderr)
        return 1
    print(json.dumps(result, separators=(',', ':')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
