"""
Interactive prompt and command-line entry point.
"""
from __future__ import annotations

import argparse
import sys
import threading

from .errors import ObjError
from .interpreter import Interpreter, Quit, END_MARKERS
from .lexer import tokenize

GREETING = """\
                          \\|||||||||||||||||/
                        --- Welcome to PyOBJ3 ---
                          /|||||||||||||||||\\
                OBJ3 (Python port) -- a port of OBJ3 2.09 
                  (SRI International, Kiniry/Goguen/Ma)
                          Type 'quit' to leave.
"""

# commands that need no terminating period
_ONE_TOKEN = {"quit", "q", "eof", "pwd", "ls", "close"}


def command_complete(buffer: str, in_loop: bool = False) -> bool:
    """Is ``buffer`` a complete OBJ3 command (so that it can be executed)?"""
    tokens = [token.text for token in tokenize(buffer)]
    if not tokens:
        return False
    keyword = tokens[0]
    if in_loop: # inside red-loop: every "t ." line is a term
        return "." in tokens or keyword in ("q", "quit", "eof")
    if keyword in ("rl", "red-loop"):
        return len(tokens) >= 2
    if keyword in ("obj", "object", "th", "theory", "mod", "module", "make"):
        return any(token in END_MARKERS for token in tokens[1:])
    if keyword in _ONE_TOKEN:
        return True
    if keyword in ("in", "input"):
        return len(tokens) >= 2
    if keyword in ("ev", "eval", "evq", "eval-quiet", "--->", "***>"):
        return True     # these run to the end of the line
    depth = 0
    for token in tokens[1:]:
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
        elif token == "." and depth <= 0:
            return True
    return False


def repl(interpreter: Interpreter, stream=None, prompt: str = "OBJ> "):
    stream = stream or sys.stdin
    interactive = stream.isatty() if hasattr(stream, "isatty") else False
    interpreter.top_level = True
    pending = ""
    while True:
        try:
            if interactive:
                sys.stdout.write(prompt if not pending else "      ")
                sys.stdout.flush()
            line = stream.readline()
        except KeyboardInterrupt:
            print()
            pending = ""
            continue
        if not line:
            break
        pending += line
        if command_complete(pending, interpreter.red_loop is not None):
            try:
                interpreter.run_text(pending, top_level=True)
            except Quit:
                break
            pending = ""
    sys.stdout.flush()


def main(argv=None) -> int:
    arg_parser = argparse.ArgumentParser(prog="pyobj3",
                                 description="OBJ3 equational logic language (Python port)")
    arg_parser.add_argument("files", nargs="*", help="OBJ files to load (as with 'in FILE')")
    arg_parser.add_argument("-q", "--quiet", action="store_true", help="no greeting")
    arg_parser.add_argument("-n", "--no-repl", action="store_true",
                    help="exit after loading the files instead of prompting")
    arg_parser.add_argument("-c", "--command", help="run OBJ text given on the command line")
    args = arg_parser.parse_args(argv)
    exit_code = [0]

    def run():
        try:
            interpreter = Interpreter()
            if args.command:
                interpreter.run_text(args.command, top_level=False)
                return
            for path in args.files:
                try:
                    interpreter.run_file(path)
                except ObjError as e:
                    print(e)
                    exit_code[0] = 1
            if not args.no_repl:
                if not args.quiet and sys.stdin.isatty():
                    print(GREETING)
                repl(interpreter)
        except Quit:
            pass

    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 * 1024 * 1024)
    thread = threading.Thread(target=run)
    thread.start()
    thread.join()
    return exit_code[0]


if __name__ == "__main__":
    sys.exit(main())
