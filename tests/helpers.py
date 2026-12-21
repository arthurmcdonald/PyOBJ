"""
Shared helpers: a fresh interpreter whose output is captured as text
"""
import io
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from pyobj3 import Interpreter


def make():
    """Return ``(interpreter, run)``; ``run(text)`` executes OBJ text and returns
    whatever it printed since the previous call."""
    out = io.StringIO()
    interpreter = Interpreter(out=out)

    def run(text, top_level=False):
        out.seek(0)
        out.truncate()
        interpreter.run_text(text, top_level=top_level)
        return out.getvalue()

    return interpreter, run
