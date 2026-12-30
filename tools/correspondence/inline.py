"""Inline saturated applications in Omega's explicit proof fragment."""

from dataclasses import replace
import re

from dependent import Application, parse_omega, render


def helpers(term):
    yield term.head
    for arg in term.args:
        yield from helpers(arg)


def expand(term, available, types, values):
    """Substitute an earlier body, preserving all arguments of partial applications."""
    args = tuple(expand(x, available, types, values) for x in term.args)
    if term.head in values:
        if term.types:
            raise ValueError("unexpected universe arguments on a formal")
        actual = values[term.head]
        call = replace(actual, args=actual.args + args)
    else:
        call = Application(term.head, tuple(types.get(x, x) for x in term.types), args)
    if call.head not in available:
        return call
    decl = available[call.head]
    sig = decl.signature
    carriers = sig.generics.carriers
    formals = sig.variables[len(carriers):]
    if len(call.args) < len(formals):
        return call
    subst = dict(zip(carriers, call.types, strict=True))
    body = expand(decl.body, available, subst, dict(zip(formals, call.args)))
    return replace(body, args=body.args + call.args[len(formals):])


def compact(program, *, keep=()):
    """Keep public interfaces, explicit receiver targets and any residual helpers."""
    available, result = {}, []
    roots = set(keep)
    for decl in program:
        sig = decl.signature
        if sig.omega.startswith("public "):
            roots.add(sig.name)
        # Formal names are distinct from all earlier names in this grammar.
        if sig.scope & available.keys():
            raise ValueError("ambiguous formal name")
        result.append(replace(decl, body=expand(decl.body, available, {}, {})))
        if sig.name not in roots:
            available[sig.name] = decl
    names = {d.signature.name for d in program}
    if not roots or roots - names:
        raise ValueError("expected existing result declarations")
    for decl in reversed(result):
        sig = decl.signature
        if sig.name in roots:
            roots.update(names.intersection(helpers(decl.body)))
            roots.update(re.findall(r"(\w+)::<", sig.omega))
    # Retained helpers stay opaque at every use, even at saturated calls.
    # This prevents duplicating their bodies in the compressed result.
    removed = {k: v for k, v in available.items() if k not in roots}
    selected = tuple(replace(d, body=expand(d.body, removed, {}, {}))
                     for d in program if d.signature.name in roots)
    rendered = render(selected, False)
    if parse_omega(rendered) != selected:
        raise ValueError("changed signatures or proof terms after serialization")
    return selected
