import argparse
import json
import sys

from .core import Error
from .handoff import SLOT_DEFAULT, SLOT_MAX
from .transport import execute


def main():
    parser = argparse.ArgumentParser(description='RPB1 resolution certificates')
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('encode', 'decode', 'verify', 'slice', 'handoff', 'restore'):
        command = commands.add_parser(name)
        command.add_argument('input')
        if name == 'slice':
            command.add_argument('id', type=int)
        if name != 'verify':
            command.add_argument('-o', required=True)
        if name in ('handoff', 'restore'):
            command.add_argument('--slot', type=int, default=SLOT_DEFAULT,
                                help=f'handoff slot in bytes (default {SLOT_DEFAULT}, max {SLOT_MAX})')
    args = parser.parse_args()
    try:
        result = execute(args.command, args.input, getattr(args, 'o', None),
                         getattr(args, 'id', None), getattr(args, 'slot', SLOT_DEFAULT))
    except (Error, OSError) as exc:
        print(str(exc) if isinstance(exc, Error) else f'io: {exc}', file=sys.stderr)
        return 1
    print(json.dumps(result, separators=(',', ':')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
