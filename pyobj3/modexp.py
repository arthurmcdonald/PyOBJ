"""
Module expressions beyond plain names: renaming, views and parameterized
modules.

Everything here is built on one primitive, :class:`Cloner`, which copies a
module (and the part of its import closure that is affected) while

* substituting sorts and operators -> instantiation by a view,
* giving sorts / operators new names -> ``M * (sort A to B, ...)``,
* qualifying the sorts of a theory -> parameter copies ``Elt.X``.

Modules that are not affected (e.g. ``NAT`` imported by ``LIST``) are shared,
never copied, so their sorts and operators stay identical everywhere.

Parameterized modules
---------------------
``obj LIST[X :: TRIV] is ... endo`` imports a *copy* of the parameter theory
whose sorts are qualified with the parameter name (``Elt.X``).  Instantiating
``LIST[V]`` with a view ``V`` from ``TRIV`` to a module clones ``LIST``,
replaces the parameter copy by the view's target, and maps every sort,
operator and equation through the view.  Satisfaction of the theory's axioms
by the view is *not* checked (OBJ3 only records it as a proof obligation).
"""
from __future__ import annotations

from typing import Callable, Optional

from .core import (Sort, Operator, Var, Literal, App, Equation, Term, retract_op,
                   subst)
from .module import Module
from .errors import ObjError
from .parser import Parser


def theory_modules(module: Module) -> list[Module]:
    return [member for member in module.closure() if member.kind == "th"]


def theory_sorts(theory: Module) -> list[Sort]:
    return [sort for member in theory_modules(theory) for sort in member.sorts]


def theory_ops(theory: Module) -> list[Operator]:
    return [op for member in theory_modules(theory) for op in member.ops]


def principal_sort(module: Module, theories_only: bool = False) -> Optional[Sort]:
    """The module's 'principal' sort: the maximal sort declared by the module
    itself, else (searching later imports first) by one of its imports."""
    order = module.order
    seen: set[int] = set()

    def visit(candidate_module: Module) -> Optional[Sort]:
        if id(candidate_module) in seen:
            return None
        seen.add(id(candidate_module))
        if candidate_module.psort is not None and (not theories_only or candidate_module.kind == "th"):
            return candidate_module.psort
        if not theories_only or candidate_module.kind == "th":
            candidates = [sort for sort in candidate_module.sorts if sort.name != "Universal"]
            if candidates:
                maximal = [sort for sort in candidates if not any(order.lt(sort, other) for other in candidates)]
                return maximal[0]
        for _, imported in reversed(candidate_module.imports):
            found = visit(imported)
            if found is not None:
                return found
        return None
    return visit(module)


class Cloner:
    """
    Copy a module with sorts/operators substituted or renamed.

    ``sort_map`` pre-seeds sort substitutions (sorts of a parameter copy mapped
    to the view's target sorts); ``op_substitutions`` maps an operator uid to
    ``("op", Operator)`` or ``("term", variables, body)``; ``replaced`` lists
    modules to swap for ``targets`` wherever they are imported; ``force``
    marks extra modules that must be copied.  ``clone`` fills in ``sort_map``
    and ``opmap`` as it creates new sorts and operators.
    """

    def __init__(self, *, sort_map=None, sort_renamer: Optional[Callable] = None,
                 op_renamer: Optional[Callable] = None, op_substitutions=None,
                 replaced=(), targets=(), force: Optional[Callable] = None):
        self.sort_map: dict[Sort, Sort] = dict(sort_map or {})
        self.sort_renamer = sort_renamer # Sort -> new name | None
        self.op_renamer = op_renamer # Operator -> new name tuple | None
        self.op_substitutions = dict(op_substitutions or {}) # op uid -> ("op", Op) | ("term", vars, body)
        self.replaced = list(replaced) # modules replaced by `targets`
        self.targets = list(targets)
        self.force = force
        self.opmap: dict[int, Operator] = {}
        self._clone_cache: dict[int, Module] = {}
        self._affected_cache: dict[int, bool] = {}

    # which modules need copying
    def _dropped(self, module: Module) -> bool:
        return any(module is replaced_module for replaced_module in self.replaced)

    def affected(self, module: Module) -> bool:
        """
        Does copying ``module`` change anything?  True when it, or anything it
        imports, is replaced, renamed or substituted. Unaffected modules are
        shared with the original rather than copied."""
        result = self._affected_cache.get(id(module))
        if result is not None:
            return result
        self._affected_cache[id(module)] = False # guards against import cycles
        result = (self._dropped(module)
             or bool(self.force and self.force(module))
             or any(self.affected(imported) for _, imported in module.imports)
             or any(sort in self.sort_map or (self.sort_renamer and self.sort_renamer(sort))
                    for sort in module.sorts)
             or any((self.op_renamer and self.op_renamer(op)) or op.uid in self.op_substitutions
                    for op in module.ops))
        self._affected_cache[id(module)] = result
        return result

    # mapping of sorts and terms
    def map_sort(self, sort: Sort) -> Sort:
        return self.sort_map.get(sort, sort)

    def map_term(self, term: Term) -> Term:
        """Translate a term of the original module into the copy."""
        term_type = type(term)
        if term_type is Var:
            return Var(term.name, self.map_sort(term.sort))
        if term_type is Literal:
            sort = self.map_sort(term.sort)
            return term if sort is term.sort else Literal(term.value, sort, term.kind)
        args = tuple(self.map_term(arg) for arg in term.args)
        op = term.op
        if op.kind == "retract":
            return App(retract_op(self.map_sort(op.retract[0]), self.map_sort(op.retract[1])), args)
        substitution = self.op_substitutions.get(op.uid)
        if substitution is not None:
            if substitution[0] == "op":
                return App(substitution[1], args)
            # The view maps this operator to a term: bind its formal
            # variables to the actual arguments.
            _, parameters, body = substitution
            return subst(body, dict(zip(parameters, args)))
        return App(self.opmap.get(op.uid, op), args)

    def clone_op(self, op: Operator, module_name: str) -> Operator:
        arity = tuple(self.map_sort(s) for s in op.arity)
        coarity = self.map_sort(op.coarity)
        renamed_op = self.op_renamer(op) if self.op_renamer else None
        if renamed_op is None:
            name, prec, gather, standard = op.name, op.prec, op.gather, op.standard
            form = [item if item[0] == "t" else ("a", item[1], self.map_sort(item[2])) for item in op.form]
        else:
            from .modbuild import OpAttrs, make_form
            attrs = OpAttrs()
            attrs.assoc = op.assoc
            if tuple(renamed_op).count("_") == op.name.count("_"):
                attrs.prec, attrs.gather = op.prec, op.gather
            name = tuple(renamed_op)
            prec, gather, form, standard = make_form(name, arity, attrs)
        cloned = Operator(name, arity, coarity, module_name, prec=prec, gather=gather,
                     form=form, standard=standard, assoc=op.assoc, comm=op.comm,
                     idem=op.idem, id_rules=op.id_rules, strat=op.strat,
                     memo=op.memo, kind=op.kind, constr=op.constr)
        return cloned

    # the copy itself
    def clone(self, module: Module, new_name: Optional[str] = None) -> Module:
        if new_name is None and id(module) in self._clone_cache:
            return self._clone_cache[id(module)]
        if not self.affected(module):
            return module # shared, not copied
        copy = Module(new_name or module.name, module.kind)
        for mode, imported in module.imports:
            if self._dropped(imported):
                for target in self.targets:
                    if all(target is not existing for _, existing in copy.imports):
                        copy.imports.append(("protecting", target))
            else:
                cloned_import = self.clone(imported)
                copy.imports.append((mode, cloned_import))
        for sort in module.sorts:
            sort_name = (self.sort_renamer(sort) if self.sort_renamer else None) or sort.name
            new_sort = Sort(sort_name, copy.name, builtin=sort.builtin)
            self.sort_map[sort] = new_sort
            copy.sorts.append(new_sort)
            if sort.builtin is not None:
                copy.bsorts.append(new_sort)
        copy.subsorts = [(self.map_sort(lower), self.map_sort(upper)) for lower, upper in module.subsorts]
        if module.psort is not None:
            copy.psort = self.map_sort(module.psort)
        pairs = []
        for op in module.ops:
            new_op = self.clone_op(op, copy.name)
            self.opmap[op.uid] = new_op
            copy.ops.append(new_op)
            pairs.append((op, new_op))
        # Identities can mention operators of this same module, so they are
        # translated only after every operator has been cloned.
        for op, new_op in pairs:
            if op.identity is not None:
                new_op.identity = self.map_term(op.identity)
        for name, variable in module.vars.items():
            copy.vars[name] = Var(name, self.map_sort(variable.sort))
        for equation in module.eqs:
            copy.eqs.append(Equation(
                self.map_term(equation.lhs),
                None if equation.rhs is None else self.map_term(equation.rhs),
                None if equation.cond is None else self.map_term(equation.cond),
                py=equation.py, py_src=equation.py_src, label=equation.label, module_name=copy.name, src=equation.src))
        copy.invalidate()
        if new_name is None:
            self._clone_cache[id(module)] = copy
        return copy


# Parameters
class ParamInfo:
    """One formal parameter ``X :: T`` of a parameterized module."""

    def __init__(self, name: str, theory: Module, copy: Module,
                 sort_pairs: dict, op_pairs: dict):
        self.name = name
        self.theory = theory
        self.copy = copy
        self.sort_pairs = sort_pairs # theory Sort -> copy Sort
        self.op_pairs = op_pairs # theory op uid -> copy Operator


def copy_theory(theory: Module, param_name: str) -> ParamInfo:
    """Copy ``theory`` with every theory sort qualified by the parameter name
    (``Elt`` -> ``Elt.X``)."""
    cloner = Cloner(sort_renamer=lambda sort: "%s.%s" % (sort.name, param_name),
                force=lambda module: module.kind == "th")
    copy = cloner.clone(theory, new_name="%s.%s" % (theory.name, param_name))
    if copy is theory: # theory without any theory module: nothing to do
        raise ObjError("parameter theory %s declares no sorts" % theory.name)
    theory_sort_set = set(theory_sorts(theory))
    sort_pairs = {sort: copied for sort, copied in cloner.sort_map.items() if sort in theory_sort_set}
    theory_op_uids = {op.uid for op in theory_ops(theory)}
    op_pairs = {uid: copied for uid, copied in cloner.opmap.items() if uid in theory_op_uids}
    return ParamInfo(param_name, theory, copy, sort_pairs, op_pairs)


# Views
class View:
    """A mapping from a theory into a target module (sorts and operators)."""

    def __init__(self, name: str, theory: Module, target: Module,
                 sortmap: dict, opmap: dict):
        self.name = name
        self.theory = theory
        self.target = target
        self.sortmap = sortmap # theory Sort -> target Sort
        self.opmap = opmap # theory op uid -> ("op", Op) | ("term", vars, body)


def _find_target_op(target: Module, name: tuple, arity: tuple,
                    coarity: Optional[Sort]) -> Optional[Operator]:
    flat = target.flat()
    best = None # fallback: a declaration whose argument sorts are larger
    for op in flat.ops:
        if op.name != name or len(op.arity) != len(arity) or op.kind == "retract":
            continue
        if op.arity == arity and (coarity is None or op.coarity is coarity):
            return op
        if best is None and all(flat.order.leq(actual, declared) for actual, declared in zip(arity, op.arity)):
            best = op
    return best


def build_view(name: str, theory: Module, target: Module, statements,
               hint: Optional[str] = None) -> View:
    """``stmts``: list of (keyword, tokens) from the view body (possibly empty,
    in which case the default view is computed)."""
    declared_sorts = theory_sorts(theory)
    declared_ops = theory_ops(theory)
    sortmap: dict[Sort, Sort] = {}
    declared_vars: dict[str, Var] = {}
    op_mappings = []
    for keyword, tokens in statements:
        if keyword == "sort":
            if "to" not in tokens:
                raise ObjError("view %s: sort mapping needs 'to'" % name)
            to_pos = tokens.index("to")
            source_name, target_name = " ".join(tokens[:to_pos]), " ".join(tokens[to_pos + 1:])
            sources = [sort for sort in theory.find_sorts(source_name) if sort in declared_sorts] if source_name else []
            if not sources:
                raise ObjError("view %s: %s is not a sort of theory %s" % (name, source_name, theory.name))
            sortmap[sources[-1]] = target.find_sort(target_name)
        elif keyword in ("var", "vars"):
            if ":" not in tokens or tokens.index(":") == 0 or tokens.index(":") + 1 >= len(tokens):
                raise ObjError("view %s: bad variable declaration" % name)
            to_pos = tokens.index(":")
            sort = theory.find_sort(tokens[to_pos + 1])
            for var_name in tokens[:to_pos]:
                declared_vars[var_name] = Var(var_name, sort)
        elif keyword == "op":
            op_mappings.append(tokens)
        else:
            raise ObjError("view %s: unexpected %s" % (name, keyword))
    # Default sort mappings: a target sort of the same name (or qualified by
    # the parameter name), else the principal sort stands in for the theory's.
    theory_principal = principal_sort(theory, theories_only=True)
    for sort in declared_sorts:
        if sort in sortmap:
            continue
        candidates = target.find_sorts(sort.name)
        if not candidates and hint:
            candidates = target.find_sorts("%s.%s" % (sort.name, hint))
        if candidates:
            sortmap[sort] = candidates[-1]
        elif sort is theory_principal:
            principal = principal_sort(target)
            if principal is None:
                raise ObjError("view %s: no principal sort in %s" % (name, target.name))
            sortmap[sort] = principal
        else:
            raise ObjError("view %s incomplete: no image for sort %s of %s"
                           % (name, sort.name, theory.name))
    flat = target.flat()

    def map_sorts(sorts):
        return tuple(sortmap.get(sort, sort) for sort in sorts)

    opmap: dict[int, tuple] = {}
    # Explicit operator mappings
    for tokens in op_mappings:
        if "to" not in tokens:
            raise ObjError("view %s: operator mapping needs 'to'" % name)
        to_pos = tokens.index("to")
        source, image = tokens[:to_pos], tokens[to_pos + 1:]
        same_name_ops = [op for op in declared_ops if op.name == tuple(source)]
        if same_name_ops:
            for op in same_name_ops:
                target_op = _find_target_op(target, tuple(image), map_sorts(op.arity),
                                    sortmap.get(op.coarity, op.coarity))
                if target_op is not None:
                    opmap[op.uid] = ("op", target_op)
                    continue
                if op.arity:
                    raise ObjError("view %s: no operator %s of rank %s in %s" % (
                        name, " ".join(image), " ".join(sort.name for sort in map_sorts(op.arity)),
                        target.name))
                body = Parser(target).parse_one(image, "view image")
                opmap[op.uid] = ("term", [], body)
        else:
            source_term = Parser(theory, declared_vars).parse_one(source, "view source term")
            if type(source_term) is not App or not all(type(source_name) is Var for source_name in source_term.args) \
                    or len({source_name.name for source_name in source_term.args}) != len(source_term.args):
                raise ObjError("view %s: left side of an operator mapping must be an "
                               "operator name or f(X1,...,Xn) with distinct variables" % name)
            image_vars = {arg.name: Var(arg.name, sortmap.get(arg.sort, arg.sort)) for arg in source_term.args}
            body = Parser(target, image_vars).parse_one(image, "view image")
            opmap[source_term.op.uid] = ("term", [image_vars[source_name.name] for source_name in source_term.args], body)
    # Default operator mappings: same name and rank; failing that, the one
    # target operator with matching sorts and attributes.
    for op in declared_ops:
        if op.uid in opmap:
            continue
        target_op = _find_target_op(target, op.name, map_sorts(op.arity), sortmap.get(op.coarity, op.coarity))
        if target_op is None:
            arity, coarity = map_sorts(op.arity), sortmap.get(op.coarity, op.coarity)
            candidates_by_rank = [candidate for candidate in flat.ops
                                  if candidate.arity == arity and candidate.coarity is coarity
                                  and candidate.kind is None
                                  and (candidate.assoc, candidate.comm, candidate.idem)
                                  == (op.assoc, op.comm, op.idem)]
            if len(candidates_by_rank) == 1:
                target_op = candidates_by_rank[0]
        if target_op is None:
            raise ObjError("view %s incomplete: no image for operator %s of %s"
                           % (name, " ".join(op.name), theory.name))
        opmap[op.uid] = ("op", target_op)
    return View(name, theory, target, sortmap, opmap)


# Instantiation
def instantiate(parameterized: Module, views: list[View], name: str) -> Module:
    """``parameterized[views...]``: clone with each parameter copy replaced by
    its view's target and the parameter's sorts/operators mapped through the view."""
    params = parameterized.params
    if len(views) != len(params):
        raise ObjError("module %s has %d parameter(s) but %d argument(s) were given"
                       % (parameterized.name, len(params), len(views)))
    sort_map: dict[Sort, Sort] = {}
    op_substitutions: dict[int, tuple] = {}
    targets: list[Module] = []
    for param, view in zip(params, views):
        if view.theory is not param.theory:
            raise ObjError("view %s is from theory %s but parameter %s of %s requires %s"
                           % (view.name, view.theory.name, param.name, parameterized.name, param.theory.name))
        for theory_sort, copy_sort in param.sort_pairs.items():
            sort_map[copy_sort] = view.sortmap[theory_sort]
        for theory_op_uid, copy_op in param.op_pairs.items():
            op_substitutions[copy_op.uid] = view.opmap[theory_op_uid]
        if all(view.target is not target for target in targets):
            targets.append(view.target)
    cloner = Cloner(sort_map=sort_map, op_substitutions=op_substitutions, replaced=[param.copy for param in params],
                targets=targets)
    instance = cloner.clone(parameterized, new_name=name)
    instance.params = []
    return instance


# Renaming
def parse_renaming(tokens: list[str]) -> list[tuple]:
    """Tokens inside ``( ... )`` -> [('sort', A, B) | ('op', [A...], [B...])]."""
    items, current = [], []
    for pos, token in enumerate(tokens):
        if token == "," and pos + 1 < len(tokens) and tokens[pos + 1] in ("sort", "op"):
            items.append(current)
            current = []
        else:
            current.append(token)
    items.append(current)
    renamings = []
    for item in items:
        if not item or item[0] not in ("sort", "op") or "to" not in item:
            raise ObjError("bad renaming element: %s" % " ".join(item))
        pos = item.index("to")
        old, new = item[1:pos], item[pos + 1:]
        if not old or not new:
            raise ObjError("bad renaming element: %s" % " ".join(item))
        if item[0] == "sort":
            renamings.append(("sort", " ".join(old), " ".join(new)))
        else:
            renamings.append(("op", old, new))
    return renamings


def rename_module(base: Module, items: list[tuple], name: str) -> Module:
    flat = base.flat()
    new_sort_names: dict[Sort, str] = {}
    new_op_names: dict[tuple, list[str]] = {}
    for item in items:
        if item[0] == "sort":
            found = base.find_sorts(item[1])
            if not found:
                raise ObjError("renaming: unknown sort %s in %s" % (item[1], base.name))
            new_sort_names[found[-1]] = item[2]
        else:
            op_name = tuple(item[1])
            if not any(op.name == op_name for op in flat.ops):
                raise ObjError("renaming: unknown operator %s in %s"
                               % (" ".join(op_name), base.name))
            new_op_names[op_name] = item[2]
    cloner = Cloner(sort_renamer=lambda sort: new_sort_names.get(sort),
                op_renamer=lambda op: new_op_names.get(op.name))
    renamed = cloner.clone(base, new_name=name)
    if renamed is base:
        raise ObjError("renaming had no effect on %s" % base.name)
    return renamed
