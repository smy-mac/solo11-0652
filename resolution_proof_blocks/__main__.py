import argparse
import json
import sys

from .core import Error
from .transport import execute


def main():
    parser = argparse.ArgumentParser(description='RPB1 resolution certificates')
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('encode', 'decode', 'verify', 'slice'):
        command = commands.add_parser(name)
        command.add_argument('input')
        if name == 'slice':
            command.add_argument('id', type=int)
        if name != 'verify':
            command.add_argument('-o', required=True)
    args = parser.parse_args()
    try:
        result = execute(args.command, args.input, getattr(args, 'o', None), getattr(args, 'id', None))
    except (Error, OSError) as exc:
        print(str(exc) if isinstance(exc, Error) else f'io: {exc}', file=sys.stderr)
        return 1
    print(json.dumps(result, separators=(',', ':')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
