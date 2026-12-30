"""Transport explicit applications under checked dependent signatures."""

from dataclasses import dataclass
import re

from telescope import Reader, Signature

FOUNDATION = "use {omega}/language/core/foundation.omg as proof;"
PRELUDE = "import Init.Prelude\n\nnamespace Transported"
END = "end Transported"


@dataclass(frozen=True)
class Application:
    head: str
    types: tuple
    args: tuple

    @classmethod
    def from_omega(cls, reader, sig, helpers):
        head = reader.name()
        types = ()
        if head in helpers:
            types = helpers[head].generics.read_args(sig.generics, reader)
        elif head not in sig.scope:
            raise ValueError(f"unbound proof name {head}")
        args = ()
        if reader.accept("("):
            args = reader.arguments(")", lambda: cls.from_omega(reader, sig, helpers))
        return cls(head, types, args)

    @classmethod
    def from_lean(cls, reader, sig, helpers):
        call = reader.accept("(")
        name = reader.name()
        types = []
        if name in helpers:
            for _ in helpers[name].generics.carriers:
                actual = reader.name()
                if not actual.startswith("x_") or actual[2:] not in sig.generics.carriers:
                    raise ValueError(f"invalid carrier {actual}")
                types.append(actual[2:])
        elif name.startswith("x_") and name[2:] in sig.scope:
            name = name[2:]
        else:
            raise ValueError(f"unbound Lean proof name {name}")
        args = []
        if call:
            while not reader.accept(")"):
                args.append(cls.from_lean(reader, sig, helpers))
        if call != bool(args or types):
            raise ValueError("expected parentheses around a nonempty application")
        return cls(name, tuple(types), tuple(args))

    def render(self, sig, helpers, lean):
        args = [arg.render(sig, helpers, lean) for arg in self.args]
        head = self.head
        if head in helpers:
            if lean:
                args = ["x_" + key for key in self.types] + args
            else:
                static = helpers[head].generics.static_args(sig.generics, self.types)
                head += "::<" + ", ".join(static) + ">"
        elif lean:
            head = "x_" + head
        if not args:
            return head
        if lean:
            return "(" + " ".join([head, *args]) + ")"
        return head + "(" + ", ".join(args) + ")"


@dataclass(frozen=True)
class Definition:
    signature: Signature
    body: Application


def declarations(source):
    """Read interfaces independently of proof syntax, keeping the body as opaque text."""
    text = re.sub(r"//[^\n]*", "", source).strip()
    if not text.startswith(FOUNDATION):
        raise ValueError("missing foundation import")
    pieces = text[len(FOUNDATION):].split(";")
    if len(pieces) < 2 or pieces.pop().strip():
        raise ValueError("expected terminated mathematical definitions")
    helpers = {}
    for piece in pieces:
        header, equal, expression = piece.partition("=")
        if not equal:
            raise ValueError("missing definition separator")
        sig = Signature.parse(header.strip() + " =", helpers)
        yield sig, expression
        helpers[sig.name] = sig


def parse_omega(source):
    helpers, program = {}, []
    for sig, expression in declarations(source):
        reader = Reader(expression)
        program.append(Definition(sig, Application.from_omega(reader, sig, helpers)))
        if reader.peek():
            raise ValueError("trailing proof tokens")
        helpers[sig.name] = sig
    return tuple(program)


def parse_lean(source, schema):
    """Read proof terms, recovering erased Omega annotations from the supplied signatures."""
    reader = Reader(source)
    helpers, program = {}, []
    reader.expect(*Reader(PRELUDE).parts)
    for sig in schema:
        reader.expect(*Reader(sig.lean).parts)
        program.append(Definition(sig, Application.from_lean(reader, sig, helpers)))
        helpers[sig.name] = sig
    reader.expect(*Reader(END).parts)
    if reader.peek():
        raise ValueError("trailing Lean tokens")
    return tuple(program)


def render(program, lean):
    helpers = {}
    lines = [PRELUDE if lean else FOUNDATION]
    for decl in program:
        sig = decl.signature
        term = decl.body.render(sig, helpers, lean)
        lines.append((sig.lean if lean else sig.omega) + "\n  " + term + ("" if lean else ";"))
        helpers[sig.name] = sig
    if lean:
        lines.append(END)
    return "\n\n".join(lines) + "\n"
