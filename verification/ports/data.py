"""Reference bindings and negative controls for data."""
from dataclasses import replace
from ..model import NegativeControl, Port


def product_function_equalities():
    for theorem, machine, right_machine, types, args, curried in (
        ("map_id", "map_identity", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("map_id'", "map_identity", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("swap_swap_eq", "swap_twice", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("map_comp_swap", "map_swap", "map_swap_right", "A, B, C, D", "f, g", "B -> A -> |prod|::Pair<C, D>"),
        ("map_comp_map", "compose_maps", "compose_maps_right", "A, B, C, D, E, F", "f, g, h, i", "A -> B -> |prod|::Pair<E, F>"),
    ):
        left = f"{machine}_left::<{types}>({args})"
        right = f"{right_machine}::<{types}>({args})"
        begin = f"refl: (f: {curried}) -> eq(f, f)"
        original = begin + f"\n): eq({left}, {right})"
        wrong = begin + f", unrelated: {curried}\n): eq({left}, unrelated)"
        yield Port(f"Prod.{theorem}", "ProductFunctionEqualities", f"ProductFunctions.{theorem}",
                   [NegativeControl(original, wrong, (f"the mathematical declaration `{machine}` is not well formed", "TypeMismatch"))],
                   axiom_dependencies=("Quot.sound",) if theorem == "swap_swap_eq" else (),
                   source_directory="data/product", source_name="function_maps.omg", source_dependencies=("operations.omg",),
                   replay=False)


def product_ports():
    first = "|prod|::first::<A, B>(p)"
    second = "|prod|::second::<A, B>(p)"
    make = "|prod|::make::<A, B>"
    pair = "|prod|::Pair<A, B>"

    def port(name, changes):
        if name in ("eta", "swap_swap", "map_map"):
            changes.append(("    transition p { |prod|::Pair::Mk { first, second } -> {} }", ""))
        controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{name}`",
                                                     "no available equality proves the stated Identity"))
                    for before, after in changes]
        return Port(f"Prod.{name}", "ProdLaws", f"Products.{name}", controls, source_directory="data/product",
                    source_name=f"{name}.omg", source_dependencies=("operations.omg",), replay=False)

    # An arbitrary endomorphism can alter a component even when its type stays the same.
    for name, result_type, left, right, wrong in [
        ("eta", pair, f"{make}({first}, {second})", "p", f"{make}(other({first}), {second})"),
        ("swap_swap", pair, "|prod|::swap::<B, A>(|prod|::swap::<A, B>(p))", "p",
         f"{make}(other({first}), {second})"),
        ("swap_prod_mk", "|prod|::Pair<B, A>", f"|prod|::swap::<A, B>({make}(a, b))",
         "|prod|::make::<B, A>(b, a)", "|prod|::make::<B, A>(b, other(a))"),
    ]:
        equality = f"|proof|::Identity::<{result_type}>({left}, "
        yield port(name, [(equality + right + ");", "(other: A -> A) -> " + equality + wrong + ");")])

    def changed_maps(name, arguments, pair, left, right, changes):
        equality = arguments + f"|proof|::Identity::<{pair}>(\n        {left},\n        "
        statement = equality + right + ");"
        return port(name, [(statement, f"(other: {domain}) -> " + equality + right.replace(original, replacement) + ");")
                           for domain, original, replacement in changes])

    maps = "(f: A -> C) -> (g: B -> D) -> "
    yield changed_maps("map_apply", maps, "|prod|::Pair<C, D>",
                       f"|prod|::map::<A, B, C, D>(f, g, {make}(a, b))",
                       "|prod|::make::<C, D>(f(a), g(b))", [("A -> C", "f(a)", "other(a)"), ("B -> D", "g(b)", "other(b)")])
    yield changed_maps("map_map", maps + "(h: C -> E) -> (i: D -> F) -> ", "|prod|::Pair<E, F>",
                       "|prod|::map::<C, D, E, F>(h, i, |prod|::map::<A, B, C, D>(f, g, p))",
                       "|prod|::map::<A, B, E, F>(|prod|::compose::<A, C, E>(h, f), |prod|::compose::<B, D, F>(i, g), p)",
                       [("C -> E", "(h, f)", "(other, f)"), ("D -> F", "(i, g)", "(other, g)")])


def product_projection_ports():
    maps = "(f: A -> C) -> (g: B -> D) -> "
    source_pair = "|prod|::swap::<A, B>(p)"
    mapped_pair = "|prod|::map::<A, B, C, D>(f, g, p)"
    for name, wrapper, parameters, output, left, right in [
        ("fst_swap", "fstSwap", "A, B", "B", f"|prod|::first::<B, A>({source_pair})", "|prod|::second::<A, B>(p)"),
        ("snd_swap", "sndSwap", "A, B", "A", f"|prod|::second::<B, A>({source_pair})", "|prod|::first::<A, B>(p)"),
        ("map_fst", "mapFst", "A, B, C, D", "C", f"|prod|::first::<C, D>({mapped_pair})", "f(|prod|::first::<A, B>(p))"),
        ("map_snd", "mapSnd", "A, B, C, D", "D", f"|prod|::second::<C, D>({mapped_pair})", "g(|prod|::second::<A, B>(p))"),
    ]:
        equality = f"|proof|::Identity::<{output}>("
        if name.startswith("map_"):
            equality = maps + equality + f"\n        {left},\n        "
        else:
            equality += left + ", "
        original = equality + right + ");"
        wrong = f"(change: {output} -> {output}) -> " + equality + f"change({right}));"
        case = f"ensures {name}_statement::<{parameters}>(p)\n{{\n"
        split = "    transition p { |prod|::Pair::Mk { first, second } -> {} }"
        failure = f"cannot prove ensures contract for `{name}`"
        reason = "no available equality proves the stated Identity"
        yield Port(f"Prod.{name}", "ProdProjections", f"ProductProjections.{wrapper}", [
            NegativeControl(original, wrong, (failure + " in the case `Mk`", reason)),
            NegativeControl(case + split, case, (failure + ":", reason)),
        ], source_directory="data/product", source_name="projections.omg", source_dependencies=("operations.omg",), replay=False)


def mathlib_option_eliminator_ports():
    def port(name, wrapper, machine, changes, axioms=()):
        reason = "no available equality proves the stated Identity"
        return Port(f"Option.elim'_{name}", "MathlibOptionEliminators", f"OptionEliminators.{wrapper}",
                    [NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
                     for old, new in changes], source_name="eliminators.omg", source_directory="data/option/map_equations",
                    source_dependencies=("definitions.omg",), mathlib_module="Mathlib.Data.Option.Defs",
                    axiom_dependencies=axioms, replay=False)

    bind = "(fallback: B) -> (f: A -> B) -> |proof|::Identity::<B>(\n        "
    none = "elim_prime::<A, B>(fallback, f, |opt|::none::<A>()), fallback)"
    yield port("none", "atNone", "elim_none", [
        (bind + none, "(other: B) -> " + bind + none.replace(", fallback)", ", other)")),
    ])
    some = "elim_prime::<A, B>(fallback, f, |opt|::some::<A>(a)), f(a))"
    yield port("some", "atSome", "elim_some", [
        (some, some.replace(", f(a))", ", fallback)")),
        (bind + some, "(other: A -> B) -> " + bind + some.replace(", f(a))", ", other(a))")),
    ])
    fbind = "(f: |opt|::Option<A> -> B) -> |proof|::Identity::<B>(\n        "
    rebuilt = "elim_prime::<A, B>(f(|opt|::none::<A>()), apply_some::<A, B>(f), x), f(x))"
    yield port("none_some", "noneSome", "elim_none_some", [
        (rebuilt, rebuilt.replace(", f(x))", ", f(|opt|::none::<A>()))")),
        (fbind + rebuilt, "(other: B) -> " + fbind + rebuilt.replace("f(|opt|::none::<A>())", "other")),
    ], ("Quot.sound",))
    same = "elim_prime::<A, B>(fallback, f, x), elim::<A, B>(x, fallback, f))"
    yield port("eq_elim", "eqElim", "elim_eq_elim", [
        (same, same.replace(", elim::<A, B>(x, fallback, f))", ", fallback)")),
        (bind + same, "(other: B) -> " + bind + same.replace("x, fallback, f)", "x, other, f)")),
    ])


def option_fallback_ports():
    none = "|opt|::none::<A>()"
    some = "|opt|::some::<A>(a)"

    def port(name, right, alternatives, *, observe=False, axioms=()):
        def end_of_law(result):
            value = f"observe({result})" if observe else result
            return f"\n        {value});\n\npublic machine {name}<"

        controls = []
        for wrong, case in alternatives:
            refusal = f"cannot prove ensures contract for `{name}`"
            if case:
                refusal += f" in the case `{case}`"
            controls.append(NegativeControl(end_of_law(right), end_of_law(wrong),
                                            (refusal, "no available equality proves the stated Identity")))
        return Port(f"Option.{name}", "OptionFallback", f"OptionFallback.{name}", controls,
                    source_directory="data/option/map_equations", source_name="fallback.omg",
                    source_dependencies=("definitions.omg", "bind_operations.omg"),
                    axiom_dependencies=axioms, replay=False)

    yield port("some_or", some, [("y", None)])
    yield port("none_or", "y", [(none, None)])
    yield port("or_some", "|opt|::some::<A>(get_default::<A>(x, a))",
               [(some, "Some"), ("x", "None")], observe=True)
    yield port("or_none", "x", [(none, "Some")])
    yield port("or_self", "x", [(none, "Some")])
    yield port("or_assoc", "fallback::<A>(x, fallback::<A>(y, z))",
               [("fallback::<A>(x, fallback::<A>(z, y))", "None"),
                ("fallback::<A>(y, z)", "Some")], observe=True)
    mapped_x = "|opt|::map::<A, B>(f, x)"
    mapped_y = "|opt|::map::<A, B>(f, y)"
    yield port("map_or", f"fallback::<B>({mapped_x}, {mapped_y})", [(mapped_x, "None"), (mapped_y, "Some")])

    # The equation for None has only one payload, so quantify over a function
    # that can change it to obtain a well-typed false conclusion.
    equation = f"|proof|::Identity::<A>(\n        get_default::<A>({none}, a),\n        a);"
    yield replace(port("getD_none", "a", []), controls=[NegativeControl(
        equation, "(change: A -> A) -> " + equation.replace("\n        a);", "\n        change(a));"),
        ("cannot prove ensures contract for `getD_none`", "no available equality proves the stated Identity"))])
    yield port("getD_some", "a", [("b", None)])
    yield port("getD_or", "get_default::<A>(x, get_default::<A>(y, a))",
               [("get_default::<A>(y, a)", "Some"), ("get_default::<A>(x, a)", "None")],
               observe=True, axioms=("propext",))
    yield port("getD_map", "f(get_default::<A>(x, a))", [("f(a)", "Some")])
    yield port("getD_join", f"get_default::<A>(get_default::<|opt|::Option<A>>(x, {some}), a)",
               [("a", "Some")], observe=True, axioms=("propext",))


def option_consumer_ports():
    def equation(name, group, original, replacement, *, case=None, axioms=()):
        diagnostic = f"cannot prove ensures contract for `{name}`"
        if case:
            diagnostic += f" in the case `{case}`"
        controls = [NegativeControl(original, replacement, (diagnostic, "no available equality proves the stated Identity"))]
        if name in ("bind_assoc", "bind_join"):
            for label, arm in (("None", "None -> {},\n"), ("Some", "Some { value } -> {}\n")):
                controls.append(NegativeControl(
                    "        |opt|::Option::" + arm, "",
                    (f"match over `Option` does not cover `Option::{label}`",),
                ))
        return Port(
            f"Option.{name}", "OptionConsumers", f"OptionConsumers.{name}", controls,
            source_directory="data/option/map_equations", source_name=f"{group}.omg",
            source_dependencies=("definitions.omg", "bind_operations.omg"),
            axiom_dependencies=axioms, replay=False,
        )

    yield equation(
        "bind_none", "bind_constructors",
        "(f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, |opt|::none::<A>()),\n"
        "        |opt|::none::<B>())",
        "(x: |opt|::Option<A>) -> (f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, x),\n"
        "        |opt|::none::<B>())",
    )
    yield equation(
        "bind_some", "bind_constructors",
        "        f(a));",
        "        |opt|::none::<B>());",
    )
    yield equation(
        "bind_fun_some", "bind_identity",
        "        x);",
        "        |opt|::none::<A>());",
        case="Some",
    )
    yield equation(
        "bind_fun_none", "bind_identity",
        "|proof|::Type<v> =\n    |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(|ops|::ignore_and_return_none::<A, B>(), x),",
        "|proof|::Type<max(u, v)> =\n"
        "    (f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, x),",
        case="Some",
    )
    yield equation(
        "bind_assoc", "bind_assoc",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, |opt|::Option<B>, |opt|::Option<C>>(|ops|::bind::<B, C>(g), f), x));",
        "        |opt|::none::<C>());",
        case="Some",
    )
    yield equation(
        "join_none", "join_constructors",
        "|proof|::Identity::<|opt|::Option<A>>(\n"
        "        |ops|::join::<A>(|opt|::none::<|opt|::Option<A>>()),\n"
        "        |opt|::none::<A>())",
        "|proof|::Identity::<|opt|::Option<|opt|::Option<A>>>(\n"
        "        |ops|::join::<|opt|::Option<A>>(|opt|::none::<|opt|::Option<|opt|::Option<A>>>()),\n"
        "        |opt|::some::<|opt|::Option<A>>(|opt|::none::<A>()))",
    )
    yield equation(
        "join_some", "join_constructors",
        "        x);",
        "        |opt|::none::<A>());",
    )
    yield equation(
        "map_eq_bind", "bind_map",
        "        |ops|::bind::<A, B>(|ops|::compose::<A, B, |opt|::Option<B>>(|opt|::some::<B>(), f), x));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_map", "bind_map",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, B, |opt|::Option<C>>(g, f), x));",
        "        |opt|::none::<C>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "map_bind", "bind_map",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, |opt|::Option<B>, |opt|::Option<C>>(|opt|::map::<B, C>(g), f), x));",
        "        |opt|::none::<C>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_join", "join_bind",
        "        |ops|::bind::<|opt|::Option<A>, B>(|ops|::bind::<A, B>(f), x));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "join_map_eq_map_join", "join_map",
        "        |opt|::map::<A, B>(f, |ops|::join::<A>(x)));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "join_join", "join_map",
        "        |ops|::join::<A>(|opt|::map::<|opt|::Option<|opt|::Option<A>>, |opt|::Option<A>>(|ops|::join::<A>(), x)));",
        "        |opt|::none::<A>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_map_comm", "join_map",
        "        |ops|::bind::<|opt|::Option<B>, B>(identity::<|opt|::Option<B>>(), |opt|::map::<|opt|::Option<A>, |opt|::Option<B>>(|opt|::map::<A, B>(f), x)));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )


def missing_sum_cases(name, parameters):
    prefix = f"ensures {name}_statement::<{parameters}>(s)\n{{\n    transition s {{\n"
    left = "        |sum|::Sum::Inl { value } -> {},\n"
    right = "        |sum|::Sum::Inr { value } -> {}\n"
    for missing, remaining in (("Inl", right), ("Inr", left)):
        yield NegativeControl(prefix + left + right, prefix + remaining,
                              (f"match over `Sum` does not cover `Sum::{missing}`",))


def sum_ports():
    maps = "(f: A -> C) -> (g: B -> D) -> "
    more_maps = "(h: C -> E) -> (i: D -> F) -> "

    def law(name, wrapper, binders, result_type, lhs, rhs, mutations, case_parameters=None):
        equality = f"{binders}|proof|::Identity::<|sum|::Sum<{result_type}>>(\n        {lhs},\n        "
        statement = equality + rhs + ");"
        refusal = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
        controls = [NegativeControl(statement, f"(other: {other_type}) -> " + equality + replacement + ");", refusal)
                    for other_type, replacement in mutations]
        if case_parameters:
            controls.extend(missing_sum_cases(name, case_parameters))
        return Port(f"Sum.{name}", "SumLaws", f"SumLaws.{wrapper}", controls, source_directory="data/sum",
                    source_name="laws.omg", source_dependencies=("operations.omg",), replay=False)

    for ctor, opposite, var, payload, level, map_type, func in [
        ("inl", "inr", "a", "A", "u", "D", "f"), ("inr", "inl", "b", "B", "v", "C", "g"),
    ]:
        value = f"|sum|::{ctor}::<A, B>({var})"
        swap = f"swap_{ctor}"
        swapped = f"|sum|::swap::<A, B>({value})"
        expected = f"|sum|::{opposite}::<B, A>({var})"
        # With equal payload types either tag type-checks, so the refusal tests which tag swap returns.
        original = (f": |proof|::Type<max(u, v)> =\n    |proof|::Identity::<|sum|::Sum<B, A>>(\n"
                    f"        {swapped},\n        {expected});")
        common = f"{payload}, {payload}"
        same_tag = (f": |proof|::Type<{level}> =\n    |proof|::Identity::<|sum|::Sum<{common}>>(\n"
                    f"        {swapped.replace('A, B', common)},\n        |sum|::{ctor}::<{common}>({var}));")
        yield Port(f"Sum.{swap}", "SumLaws", "SumLaws.swap" + ctor.title(),
                   [NegativeControl(original, same_tag, (f"cannot prove ensures contract for `{swap}`",
                                                         "no available equality proves the stated Identity"))],
                   source_directory="data/sum", source_name="laws.omg", source_dependencies=("operations.omg",),
                   replay=False)
        yield law(f"map_{ctor}", "map" + ctor.title(), maps, "C, D", f"|sum|::map::<A, B, C, D>(f, g, {value})",
                  f"|sum|::{ctor}::<C, D>({func}({var}))", [(map_type, f"|sum|::{opposite}::<C, D>(other)")])

    yield law("swap_swap", "swapSwap", "", "A, B", "|sum|::swap::<B, A>(|sum|::swap::<A, B>(s))", "s",
              [("|sum|::Sum<A, B> -> |sum|::Sum<A, B>", "other(s)")], case_parameters="A, B")
    left_comp = "|sum|::compose::<A, C, E>(h, f)"
    right_comp = "|sum|::compose::<B, D, F>(i, g)"
    rhs = f"|sum|::map::<A, B, E, F>({left_comp}, {right_comp}, s)"
    yield law("map_map", "mapMap", maps + more_maps, "E, F",
              "|sum|::map::<C, D, E, F>(h, i, |sum|::map::<A, B, C, D>(f, g, s))", rhs,
              [("A -> E", rhs.replace(left_comp, "other")), ("B -> F", rhs.replace(right_comp, "other"))],
              case_parameters="A, B, C, D, E, F")


def sum_observer_ports():
    for side, other in (("left", "right"), ("right", "left")):
        for case, var in (("inl", "a"), ("inr", "b"), ("swap", "s")):
            name = f"is_{side}_{case}"
            if case == "swap":
                observed = f"|obs|::is_{side}::<B, A>(|sum|::swap::<A, B>(s))"
                expected = f"|obs|::is_{other}::<A, B>(s)"
                wrong = f"|obs|::is_{side}::<A, B>(s)"
            else:
                observed = f"|obs|::is_{side}::<A, B>(|sum|::{case}::<A, B>({var}))"
                expected, wrong = (("true", "false") if (side == "left") == (case == "inl")
                                   else ("false", "true"))
            controls = [NegativeControl(f"{observed}, {expected}", f"{observed}, {wrong}",
                                        (f"cannot prove ensures contract for `{name}`",
                                         "no available equality proves the stated Identity"))]
            if case == "swap":
                controls.extend(missing_sum_cases(name, "A, B"))
            yield Port(f"Sum.is{side.title()}_{case}", "SumObservers", f"SumObservers.{side}{case.title()}",
                       controls, source_directory="data/sum", source_name="is_laws.omg",
                       source_dependencies=("observations.omg", "operations.omg"), replay=False)


def sum_eliminator_ports():
    def control(machine, carrier, left, right, binder, wrong, case=None):
        goal = f"|proof|::Identity::<{carrier}>(\n        {left},\n        {right});"
        changed = f"(other: {binder}) -> |proof|::Identity::<{carrier}>(\n        {left},\n        {wrong});"
        failure = f"cannot prove ensures contract for `{machine}`"
        if case:
            failure += f" in the case `{case}`"
        return NegativeControl(goal, changed, (failure, "no available equality proves the stated Identity"))

    def observed(machine, left, right):
        return control(machine + "_proof", "Y", f"observe({left})", f"observe({right})", "R -> Y", f"other({right})")

    def port(name, wrapper, controls):
        return Port(f"Sum.{name}", "SumEliminators", f"SumEliminators.{wrapper}", controls,
                    source_directory="data/sum", source_name="eliminators.omg", source_dependencies=("operations.omg",),
                    replay=False)

    for ctor, wrapper, argument, domain, function in [
        ("inl", "atLeft", "a", "A", "f"), ("inr", "atRight", "b", "B", "g"),
    ]:
        name = f"elim_{ctor}"
        arguments = f"::<A, B, R>(f, g, |sum|::{ctor}::<A, B>({argument}))"
        right = f"{function}({argument})"
        yield port(name, wrapper, [
            control(name, "R", "elim" + arguments, right, domain + " -> R", f"other({argument})"),
            observed(name, "elim_proof" + arguments, right),
        ])

    mapped = "::<C, D, R>(h, i, |sum|::map::<A, B, C, D>(f, g, s))"
    compositions = "::<A, B, R>({fn}::<A, C, R>(h, f), {fn}::<B, D, R>(i, g), s)"
    right = "elim" + compositions.format(fn="|sum|::compose")
    yield port("elim_map", "afterMap", [
        control("elim_map", "R", "elim" + mapped, right, "C -> R", right.replace("(h, f)", "(other, f)"), "Inl"),
        control("elim_map", "R", "elim" + mapped, right, "D -> R", right.replace("(i, g)", "(other, g)"), "Inr"),
        observed("elim_map", "elim_proof" + mapped, "elim_proof" + compositions.format(fn="compose_proof")),
    ])


def sum_map_observation_ports():
    for side, other, parameter, result, function, present, wrapper in [
        ("left", "right", "A", "C", "f", "Inl", "Left"),
        ("right", "left", "B", "D", "g", "Inr", "Right"),
    ]:
        for kind in ("is", "get"):
            name = f"{kind}_{side}_map"
            observation = f"|obs|::{kind}_{side}::<A, B>(s)"
            if kind == "is":
                upstream = f"Sum.is{wrapper}_map"
                lean = f"{side}Map"
                expected = observation
                wrong = f"|obs|::is_{other}::<A, B>(s)"
                case = "Inl"
            else:
                upstream = f"Sum.get{wrapper}?_map"
                lean = f"get{wrapper}Map"
                expected = f"map_optional::<{parameter}, {result}>({function}, {observation})"
                wrong = f"|obs|::none::<{result}>()"
                case = present
            refusal = (f"cannot prove ensures contract for `{name}` in the case `{case}`",
                       "no available equality proves the stated Identity")
            controls = [NegativeControl(f"        {expected});", f"        {wrong});", refusal)]
            if kind == "get":
                # Both functions have the same type and can return different payloads.
                functions = "(f: A -> C) -> (g: B -> D) -> "
                statement = (functions + f"|proof|::Identity::<|opt|::Optional<{result}>>(\n"
                             + f"        |obs|::get_{side}::<C, D>(|sum|::map::<A, B, C, D>(f, g, s)),\n"
                             + f"        {expected});")
                changed = f"(other: {parameter} -> {result}) -> " + statement.replace(
                    f">({function}, {observation})", f">(other, {observation})")
                controls.append(NegativeControl(statement, changed, refusal))
            controls.extend(missing_sum_cases(name, "A, B, C, D"))
            yield Port(upstream, "SumObservers", f"SumObservers.{lean}", controls, source_directory="data/sum",
                       source_name="map_observations.omg", source_dependencies=("operations.omg", "observations.omg"),
                       replay=False)

    # Applying either inverse declaration to a sum unfolds to its double-swap equation.
    double_swap = next(port for port in sum_ports() if port.name == "Sum.swap_swap")
    for name, wrapper in [("swap_leftInverse", "leftInverse"), ("swap_rightInverse", "rightInverse")]:
        yield replace(double_swap, name=f"Sum.{name}", lean_file="MathlibSumSwap",
                      lean_theorem=f"MathlibSumSwap.{wrapper}", mathlib_module="Mathlib.Data.Sum.Basic")


def sum_getter_ports():
    for side, opposite, output, other, level, other_level in [
        ("left", "right", "A", "B", "u", "v"), ("right", "left", "B", "A", "v", "u"),
    ]:
        for case, var, payload in [("inl", "a", "A"), ("inr", "b", "B"), ("swap", "s", "")]:
            name = f"get_{side}_{case}"
            refusal = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
            observed = f"|obs|::get_{side}::<A, B>(|sum|::{case}::<A, B>({var}))"
            if case == "swap":
                expected = f"|obs|::get_{opposite}::<A, B>(s)"
                goal = f"|obs|::get_{side}::<B, A>(|sum|::swap::<A, B>(s)), "
                changes = [(goal + expected, goal + f"|obs|::none::<{other}>()")]
            elif payload == output:
                changes = [(observed + f", |obs|::some::<{output}>({var})", observed + f", |obs|::none::<{output}>()")]
            else:
                # Give both sides the input's payload type. Returning Some(value) is well typed and false.
                original = (f"Type<{level}> =\n    |proof|::Identity::<|opt|::Optional<{output}>>("
                            + observed + f", |obs|::none::<{output}>())")
                common = observed.replace("A, B", f"{payload}, {payload}")
                wrong = (f"Type<{other_level}> =\n    |proof|::Identity::<|opt|::Optional<{payload}>>("
                         + common + f", |obs|::some::<{payload}>({var}))")
                changes = [(original, wrong)]
            controls = [NegativeControl(before, after, refusal) for before, after in changes]
            if case == "swap":
                controls.extend(missing_sum_cases(name, "A, B"))
            yield Port(f"Sum.get{side.title()}?_{case}", "SumGetters", f"SumGetters.{side}{case.title()}", controls,
                       source_directory="data/sum", source_name="get_laws.omg",
                       source_dependencies=("observations.omg", "operations.omg"), replay=False)


def mathlib_product_map_ports():
    module = "Mathlib.Data.Prod.Basic"
    # LeftInverse and RightInverse here both unfold to swap (swap p) = p for every p.
    double_swap = next(port for port in product_ports() if port.name == "Prod.swap_swap")
    for name, wrapper in [("swap_leftInverse", "swapLeftInverse"), ("swap_rightInverse", "swapRightInverse")]:
        yield replace(double_swap, name=f"Prod.{name}", lean_file="MathlibProductMaps",
                      lean_theorem=f"MathlibProductMaps.{wrapper}", mathlib_module=module)

    for name, machine, wrapper, args, binders, lhs, rhs, changes, axioms in [
        ("Prod.map_apply'", "map_apply_pair", "mapApplyPair", "A, B, C, D", "(f: A -> C) -> (g: B -> D) -> ",
         "|prod|::map::<A, B, C, D>(f, g, p)", "|prod|::make::<C, D>(f(|prod|::first::<A, B>(p)), g(|prod|::second::<A, B>(p)))",
         [("A -> C", "(f(", "(other("), ("B -> D", ", g(", ", other(")], ()),
        ("Function.Semiconj.swap_map", "swap_map", "swapMap", "A, B", "(f: A -> A) -> (g: B -> B) -> ",
         "|prod|::swap::<A, B>(|prod|::map::<A, B, A, B>(f, g, p))",
         "|prod|::map::<B, A, B, A>(g, f, |prod|::swap::<A, B>(p))",
         [("A -> A", ", f,", ", other,"), ("B -> B", "(g,", "(other,")], ("Quot.sound",)),
    ]:
        result = "C, D" if machine == "map_apply_pair" else "B, A"
        equality = binders + f"|proof|::Identity::<|prod|::Pair<{result}>>(\n        {lhs},\n        "
        original = equality + rhs + ");"
        reason = "no available equality proves the stated Identity"
        branch_error = (f"cannot prove ensures contract for `{machine}` in the case `Mk`", reason)
        controls = [NegativeControl(original, f"(other: {domain}) -> " + equality + rhs.replace(old, new) + ");",
                                    branch_error) for domain, old, new in changes]
        header = f"ensures {machine}_statement::<{args}>(p)\n{{\n"
        controls.append(NegativeControl(header + "    transition p { |prod|::Pair::Mk { first, second } -> {} }",
                                        header, (f"cannot prove ensures contract for `{machine}`:", reason)))
        yield Port(name, "MathlibProductMaps", f"MathlibProductMaps.{wrapper}", controls, source_directory="data/product",
                   source_name="mathlib_map.omg", source_dependencies=("operations.omg",), mathlib_module=module,
                   axiom_dependencies=axioms, replay=False)


def product_projection_control(field, carrier, cast):
    result = f"|prod|::{field}::<A, B>(cast_pair::<u,v,w,N,A,B>(ca, cb, n)), {cast}(n))"
    statement = (f"n: N, eq: {carrier} -> {carrier} -> |proof|::Strict<q>,\n"
                 f"    refl: (x: {carrier}) -> eq(x, x)\n): eq({result} =")
    changed = statement.replace("n: N, eq:", "n: N, other: N, eq:").replace(f", {cast}(n)) =", f", {cast}(other)) =")
    return NegativeControl(statement, changed, ("TypeMismatch",))


def product_integer_cast_ports():
    def port(name, theorem, source, controls):
        return Port("Prod." + name, "MathlibProductIntegerCast", "ProductIntegerCast." + theorem,
                    controls, mathlib_module="Mathlib.Data.Int.Cast.Prod", source_directory="data/product",
                    source_name=source, source_dependencies=("operations.omg",),
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)
    # The projection law accepts either integer or natural casts as its two functions.
    for proj, field, carrier, cast in [("fst", "first", "A", "ca"), ("snd", "second", "B", "cb")]:
        yield port(proj + "_intCast", field, "natural_cast.omg", [product_projection_control(field, carrier, cast)])
    def false(old, new):
        return NegativeControl(old, new, ("TypeMismatch",))
    yield port("instAddGroupWithOne._proof_1", "fromNat", "integer_cast.omg", [
        false("ea(ia(of_nat(x)), ca(x))", "ea(ia(of_nat(x)), ia(of_nat(x)))"),
        false("eb(ib(of_nat(x)), cb(x))", "eb(ib(of_nat(x)), ib(of_nat(x)))")])
    for number, theorem, left, right, changed_left, changed_right, lhs in [
        (2, "fromNeg", "neg_a(ca(succ(x)))", "neg_b(cb(succ(x)))", "ca(succ(x))", "cb(succ(x))",
         "|prod|::make::<A,B>(ia(neg_succ(x)), ib(neg_succ(x)))"),
        (3, "subtract", "add_a(a, neg_a(c))", "add_b(b, neg_b(d))", "add_a(a, c)", "add_b(b, d)",
         "|prod|::make::<A,B>(sub_a(a, c), sub_b(b, d))"),
        (4, "zeroScalar", "zero_a", "zero_b", "a", "b",
         "|prod|::make::<A,B>(int_a(z, a), int_b(z, b))"),
        (5, "succScalar", "add_a(int_a(of_nat(x), a), a)", "add_b(int_b(of_nat(x), b), b)", "int_a(of_nat(x), a)", "int_b(of_nat(x), b)",
         "|prod|::make::<A,B>(int_a(of_nat(succ(x)), a), int_b(of_nat(succ(x)), b))"),
        (6, "negScalar", "neg_a(int_a(of_nat(succ(x)), a))", "neg_b(int_b(of_nat(succ(x)), b))", "int_a(of_nat(succ(x)), a)", "int_b(of_nat(succ(x)), b)",
         "|prod|::make::<A,B>(int_a(neg_succ(x), a), int_b(neg_succ(x), b))"),
        (7, "cancelNeg", "zero_a", "zero_b", "a", "b",
         "|prod|::make::<A,B>(add_a(neg_a(a), a), add_b(neg_b(b), b))"),
    ]:
        def result(a, b):
            return f"): ep({lhs},\n      |prod|::make::<A,B>({a}, {b})) ="
        original = result(left, right)
        yield port(f"instAddGroupWithOne._proof_{number}", theorem, "integer_cast.omg", [
            false(original, result(changed_left, right)), false(original, result(left, changed_right))])


def product_natural_cast_ports():
    def false(old, new):
        return NegativeControl(old, new, ("TypeMismatch",))
    def port(name, theorem, controls):
        return Port("Prod." + name, "MathlibProductNaturalCast", "ProductNaturalCast." + theorem,
                    controls, mathlib_module="Mathlib.Data.Nat.Cast.Prod", source_directory="data/product",
                    source_name="natural_cast.omg", source_dependencies=("operations.omg",),
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)
    for proj, field, carrier, cast in [("fst", "first", "A", "ca"), ("snd", "second", "B", "cb")]:
        yield port(proj + "_natCast", field, [product_projection_control(field, carrier, cast)])
        numeral = (f"|prod|::{field}::<A, B>(cast_pair::<u,v,w,N,A,B>(ca, cb, succ(succ(k)))), "
                   f"{cast}(succ(succ(k))))")
        yield port(proj + "_ofNat", field + "Numeral", [false(numeral, numeral.replace(
            f", {cast}(succ(succ(k))))", f", {cast}(succ(k)))"))])
    yield port("instAddMonoidWithOne._proof_1", "zeroCast", [
        false("left: ea(ca(z), zero_a)", "left: ea(ca(z), ca(z))"),
        false("right: eb(cb(z), zero_b)", "right: eb(cb(z), cb(z))")])
    pair = "|prod|::make::<A,B>(add_a(ca(n), one_a), add_b(cb(n), one_b))) ="
    yield port("instAddMonoidWithOne._proof_2", "successorCast", [
        false(pair, pair.replace("add_a(ca(n), one_a)", "ca(n)")),
        false(pair, pair.replace("add_b(cb(n), one_b)", "cb(n)"))])


def dependent_function_cast_ports():
    def wrong_argument(machine, before, after):
        return NegativeControl(before, after, (f"mathematical declaration `{machine}`", "TypeMismatch"))
    point = ("n: N, i: I,\n    eq: fiber(i) -> fiber(i) -> |proof|::Strict<w>, "
             "refl: (x: fiber(i)) -> eq(x, x)\n"
             "): eq(pointwise::<u,v,N,I>(fiber, cast_at, n, i), cast_at(i, n))")
    apply = wrong_argument("cast_apply", point, point.replace("n: N,", "n: N, other: N,").replace(
        ", cast_at(i, n))", ", cast_at(i, other))"))
    def whole(machine, lhs, rhs):
        arguments = ("n: N,\n    eq: ((i: I) -> fiber(i)) -> ((i: I) -> fiber(i)) -> |proof|::Strict<w>,\n"
                     "    refl: (f: (i: I) -> fiber(i)) -> eq(f, f)\n")
        result = f"): eq({lhs}::<u,v,N,I>(fiber, cast_at, n), {rhs}::<u,v,N,I>(fiber, cast_at, n))"
        changed = result.replace(f"{rhs}::<u,v,N,I>(fiber, cast_at, n)", f"{rhs}::<u,v,N,I>(fiber, cast_at, other)")
        return wrong_argument(machine, arguments + result, arguments.replace("n: N,", "n: N, other: N,") + changed)
    def branch(case, carrier):
        before = (f"c: C, x: {carrier}):\n    "
                  f"eq(joined::<A,B,C>(c, |sum|::{case}::<A,B>(x)), c) = refl(c)")
        return wrong_argument(case + "_agrees", before, before.replace("c: C,", "c: C, other: C,").replace(
            "(x)), c) =", "(x)), other) ="))
    for module_type, cast in [("Nat", "natCast"), ("Int", "intCast")]:
        module = f"Mathlib.Data.{module_type}.Cast.Pi"
        wrapper = module_type + "FunctionCast"
        for name, theorem, controls in [
            ("Pi." + cast + "_apply", "applyCast", [apply]),
            ("Pi." + cast + "_def", "definition", [whole("cast_function", "pointwise", "by_index")]),
            ("Pi." + cast + "_def._simp_1", "reverseDefinition", [whole("cast_function_reverse", "by_index", "pointwise")]),
            (f"Sum.elim_{cast}_{cast}", "sumCast", [branch("inl", "A"), branch("inr", "B")]),
        ]:
            sum_elim = theorem == "sumCast"
            yield Port(name, "Mathlib" + wrapper, wrapper + "." + theorem, controls,
                       mathlib_module=module, source_directory="data/sum",
                       source_name="cast_eliminator.omg" if sum_elim else "function_cast.omg",
                       source_dependencies=("operations.omg", "eliminators.omg") if sum_elim else (),
                       axiom_dependencies=("Quot.sound",) if sum_elim else (), replay=False)


PORTS = (
    *option_consumer_ports(),
    *option_fallback_ports(),
    *mathlib_option_eliminator_ports(),
    *sum_ports(),
    *sum_getter_ports(),
    *sum_map_observation_ports(),
    *sum_eliminator_ports(),
    *sum_observer_ports(),
    *mathlib_product_map_ports(),
    *product_ports(),
    *product_function_equalities(),
    *product_projection_ports(),
    Port(
        "Option.map_none", "OptionMap", "optionMapNone",
        [NegativeControl(
            "(f: A -> B) -> |proof|::Identity::<|opt|::Option<B>>(\n"
            "        |opt|::map::<A, B>(f, |opt|::none::<A>()), |opt|::none::<B>());",
            "(x: |opt|::Option<A>) -> (f: A -> B) -> |proof|::Identity::<|opt|::Option<B>>(\n"
            "        |opt|::map::<A, B>(f, x), |opt|::none::<B>());",
            ("cannot prove ensures contract for `map_none`", "no available equality proves the stated Identity"),
        )],
        source_directory="data/option/map_equations", source_name="map_none.omg",
        source_dependencies=("definitions.omg",), replay=False,
    ),
    Port(
        "Option.map_some", "OptionMap", "optionMapSome",
        [NegativeControl(
            "|opt|::some::<B>(f(a)));", "|opt|::none::<B>());",
            ("cannot prove ensures contract for `map_some`", "no available equality proves the stated Identity"),
        )],
        source_directory="data/option/map_equations", source_name="map_some.omg",
        source_dependencies=("definitions.omg",), replay=False,
    ),
    Port(
        "Option.map_id_apply", "OptionMap", "optionMapIdApply",
        [
            NegativeControl(
                "identity::<A>(), x), x);", "identity::<A>(), x), |opt|::none::<A>());",
                ("cannot prove ensures contract for `map_id_apply` in the case `Some`",
                 "no available equality proves the stated Identity"),
            ),
            NegativeControl(
                "        |opt|::Option::None -> {},\n", "",
                ("match over `Option` does not cover `Option::None`",),
            ),
            NegativeControl(
                "        |opt|::Option::Some { value } -> {}\n", "",
                ("match over `Option` does not cover `Option::Some`",),
            ),
        ],
        source_directory="data/option/map_equations", source_name="map_id_apply.omg",
        source_dependencies=("definitions.omg",), axiom_dependencies=("propext", "Quot.sound"),
        replay=False,
    ),
    Port(
        "Option.map_map", "OptionMap", "optionMapMap",
        [
            NegativeControl(
                "map::<A, C>(compose::<A, B, C>(g, f), x));", "Option::None);",
                ("cannot prove ensures contract for `map_map` in the case `Some`",
                 "no available equality proves the stated Identity"),
            ),
            NegativeControl(
                "        Option::None -> {},\n", "",
                ("match over `Option` does not cover `Option::None`",),
            ),
            NegativeControl(
                "        Option::Some { value } -> {}\n", "",
                ("match over `Option` does not cover `Option::Some`",),
            ),
        ],
        source_directory="data/option/map_map",
        axiom_dependencies=("propext",), replay=False,
    ),
    *product_integer_cast_ports(),
    *product_natural_cast_ports(),
    *dependent_function_cast_ports(),
)
