"""Lower checked Lean application trees and lift local unary functions into Omega helpers."""

import json

from dependent import Application, Definition
from telescope import Signature


def var(name):
    return Application(name, (), ())


def heads(term):
    yield term.head
    for arg in term.args:
        yield from heads(arg)


def lower_extracted(report, theorems, signatures):
    """Decode one axiom-checked Extract.lean result per theorem, in dependency order."""
    compiler = Lowering()
    lines = report.splitlines()
    for theorem, interface in theorems.items():
        prefix = f"proof-term {theorem} "
        trees = [line[len(prefix):] for line in lines if line.startswith(prefix)]
        if len(trees) != 1:
            raise ValueError(f"expected exactly one proof of {theorem}")
        compiler.theorem(theorem, signatures[interface], json.loads(trees[0]))
    return tuple(compiler.program)


class Lowering:
    def __init__(self):
        self.globals = {}  # Lean constant to an earlier Omega declaration
        self.helpers = {}
        self.program = []

    def add(self, sig, body):
        self.program.append(Definition(sig, body))
        self.helpers[sig.name] = sig

    def theorem(self, name, sig, tree):
        scope = tuple(map(var, sig.variables))
        self.add(sig, self.term(sig, tree, scope))
        self.globals[name] = sig.name

    def term(self, sig, node, scope, *, lifting=False):
        def read(child):
            return self.term(sig, child, scope, lifting=lifting)

        if node.keys() == {"var"}:
            index = node["var"]
            if not 0 <= index < len(scope):
                raise ValueError("out-of-scope local")
            return scope[index]
        if node.keys() == {"const"}:
            name = self.globals.get(node["const"])
            if not name or self.helpers[name].generics.carriers:
                raise ValueError(f"unsupported global {node['const']}")
            return var(name)
        if node.keys() == {"fn", "args"}:
            head = node["fn"]
            if head.keys() == {"const"}:
                name = self.globals.get(head["const"])
                if name and self.helpers[name].generics.carriers:
                    return self.carrier_call(sig, name, tuple(map(read, node["args"])))
            fn = read(head)
            return Application(fn.head, fn.types, fn.args + tuple(map(read, node["args"])))
        if node.keys() == {"let", "body"}:
            rhs = read(node["let"])
            return self.term(sig, node["body"], scope + (rhs,), lifting=lifting)
        if node.keys() == {"domain", "result", "body"} and not lifting:
            return self.lift(sig, node, scope)
        raise ValueError("unsupported expression or nested lambda")

    def carrier_call(self, sig, name, args):
        """Lean inserts implicit carriers before the ordinary helper arguments."""
        generic = self.helpers[name].generics
        count = len(generic.carriers)
        if any(arg.types or arg.args for arg in args[:count]):
            raise ValueError("expected plain carrier arguments")
        carriers = tuple(arg.head for arg in args[:count])
        generic.static_args(sig.generics, carriers)
        return Application(name, carriers, args[count:])

    def lift(self, sig, node, scope):
        """Capture the ordered outer telescope and translate the fresh parameter by position."""
        key = "lifted_arg"
        helper = f"lifted_{len(self.program)}"
        if {key, helper} & (sig.scope | self.helpers.keys() | {sig.name}):
            raise ValueError("name collision during lambda lifting")
        extended = scope + (var(key),)
        domain = self.term(sig, node["domain"], scope, lifting=True)
        result = self.term(sig, node["result"], extended, lifting=True)
        body = self.term(sig, node["body"], extended, lifting=True)

        # A prefix through the last use also includes dependencies in binder types.
        carriers = tuple(sig.generics.carriers)
        params = sig.variables[len(carriers):]
        used = set(heads(domain)) | set(heads(result)) | set(heads(body))
        n = max((i for i, name in enumerate(params, 1) if name in used), default=0)
        binders = sig.omega[sig.omega.index("<"):sig.parameter_ends[n]]
        if n:
            binders += ","
        header = (f"let {helper}{binders}\n    {key}: {domain.render(sig, self.helpers, False)}"
                  f"\n): {result.render(sig, self.helpers, False)} =")
        self.add(Signature.parse(header, self.helpers), body)
        captured = scope[len(carriers):len(carriers) + n]
        return Application(helper, carriers, captured)
