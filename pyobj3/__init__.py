"""
PyOBJ3 -- a Python port of the OBJ3 equational logic programming language.
"""
from .interpreter import Interpreter, Quit
from .errors import ObjError, ParseError, ModuleError

__all__ = ["Interpreter", "Quit", "ObjError", "ParseError", "ModuleError"]
__version__ = "0.1.0"
