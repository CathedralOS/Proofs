"""Read Omega's dependent signatures under the separate Strict-to-Prop interpretation."""

from dataclasses import dataclass
import re


class Reader:
    def __init__(self, text):
        tokens = list(re.finditer(r"[A-Za-z0-9_]+|\|proof\||::|:=|->|\S", text))
        self.parts = [token.group() for token in tokens]
        self.ends = [token.end() for token in tokens]
        self.index = 0

    def peek(self, offset=0):
        i = self.index + offset
        return self.parts[i] if i < len(self.parts) else None

    def accept(self, token):
        if self.peek() != token:
            return False
        self.index += 1
        return True

    def expect(self, *tokens):
        for token in tokens:
            if not self.accept(token):
                raise ValueError(f"expected {token!r}, found {self.peek()!r}")

    def name(self):
        name = self.peek()
        if not re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name or ""):
            raise ValueError(f"expected an identifier, found {name!r}")
        self.index += 1
        return name

    def arguments(self, end, read):
        values = [read()]
        while self.accept(","):
            values.append(read())
        self.expect(end)
        return tuple(values)


@dataclass(frozen=True)
class Generics:
    levels: tuple
    carriers: dict
    strict: str

    @classmethod
    def parse(cls, reader):
        reader.expect("<")
        levels, carriers = [], {}
        while True:
            key = reader.name()
            if key in levels or key in carriers:
                raise ValueError(f"duplicate generic {key}")
            reader.expect(":", "|proof|", "::")
            if not carriers and reader.accept("Level"):
                levels.append(key)
            else:
                reader.expect("Type", "<")
                level = reader.name()
                reader.expect(">")
                if level not in levels:
                    raise ValueError(f"unbound universe {level}")
                carriers[key] = level
            if reader.accept(">"):
                break
            reader.expect(",")
        extra = set(levels) - set(carriers.values())
        if len(extra) > 1:
            raise ValueError("expected at most one separate proposition universe")
        return cls(tuple(levels), carriers, next(iter(extra), ""))

    def static_args(self, caller, types):
        """Reconstruct explicit Omega universes from the actual carrier permutation."""
        if len(types) != len(self.carriers) or not set(types) <= caller.carriers.keys():
            raise ValueError("wrong helper type arguments")
        substitution = {}
        for level, actual in zip(self.carriers.values(), types):
            target = caller.carriers[actual]
            if substitution.setdefault(level, target) != target:
                raise ValueError("inconsistent helper universe")
        if not self.strict:
            return types  # Data-only helpers infer all universes.
        if not caller.strict:
            raise ValueError("missing proposition universe")
        substitution[self.strict] = caller.strict
        return tuple(substitution[key] for key in self.levels) + types

    def read_args(self, caller, reader):
        reader.expect("::", "<")
        args = reader.arguments(">", reader.name)
        types = args[len(self.levels):] if self.strict else args
        if self.static_args(caller, types) != args:
            raise ValueError("unsupported helper universe instantiation")
        return types


def read_type(reader, scope, generics, helpers):
    def recurse():
        return read_type(reader, scope, generics, helpers)

    if reader.accept("("):
        if reader.peek(1) == ":":
            name = reader.name()
            if name in scope or name in helpers:
                raise ValueError(f"shadowed binder {name}")
            reader.expect(":")
            domain = recurse()
            reader.expect(")", "->")
            result = read_type(reader, scope | {name}, generics, helpers)
            return f"(∀ (x_{name} : {domain}), {result})"
        value = recurse()
        reader.expect(")")
    elif reader.accept("|proof|"):
        reader.expect("::", "Strict", "<", generics.strict, ">")
        value = "Prop"
    else:
        name = reader.name()
        if name in helpers:
            types = helpers[name].generics.read_args(generics, reader)
            value = " ".join([name, *("x_" + t for t in types)])
        elif name in scope:
            value = "x_" + name
        else:
            raise ValueError(f"unbound name in type: {name}")
        if reader.accept("("):
            args = reader.arguments(")", recurse)
            value = "(" + " ".join((value, *args)) + ")"
    if reader.accept("->"):
        return f"({value} → {recurse()})"
    return value


@dataclass(frozen=True)
class Signature:
    name: str
    generics: Generics
    scope: frozenset
    omega: str
    lean: str
    variables: tuple = ()
    lean_type: str = ""
    parameter_ends: tuple = ()

    @classmethod
    def parse(cls, header, helpers):
        reader = Reader(header)
        reader.accept("public")
        reader.expect("let")
        name = reader.name()
        if name in helpers or name.startswith("x_"):
            raise ValueError(f"ambiguous declaration name {name}")
        generic = Generics.parse(reader)
        scope = set(generic.carriers)
        variables = list(generic.carriers)
        binders = [f"(x_{k} : Type u_{v})" for k, v in generic.carriers.items()]
        reader.expect("(")
        ends = [reader.ends[reader.index - 1]]
        while True:
            key = reader.name()
            if key in scope or key in generic.levels or key in helpers:
                raise ValueError(f"ambiguous binder {key}")
            reader.expect(":")
            binders.append(f"(x_{key} : {read_type(reader, scope, generic, helpers)})")
            ends.append(reader.ends[reader.index - 1])
            scope.add(key)
            variables.append(key)
            if reader.accept(")"):
                break
            reader.expect(",")
        reader.expect(":")
        result = read_type(reader, scope, generic, helpers)
        reader.expect("=")
        if reader.peek():
            raise ValueError("trailing signature tokens")
        used = [f"u_{v}" for v in generic.levels if v != generic.strict]
        universes = ".{" + ", ".join(used) + "}" if used else ""
        kind = "def" if result in {"x_" + t for t in generic.carriers} else "theorem"
        lean = f"{kind} {name}{universes}\n    " + "\n    ".join(binders) + f" : {result} :="
        return cls(name, generic, frozenset(scope), header, lean,
                   tuple(variables), f"∀ {' '.join(binders)}, {result}", tuple(ends))
