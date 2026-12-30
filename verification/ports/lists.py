"""Reference bindings and negative controls for lists."""
from ..model import NegativeControl, Port


def interval_control(machine, original, replacement, reason="no available equality"):
    return NegativeControl(original, replacement, (f"cannot prove ensures contract for `ico_{machine}`", reason))


def list_prefix_port(source, name, wrapper, machine, changes, axioms):
    lean_file, module = source
    controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`",))
                for before, after in changes]
    return Port(f"List.{name}", lean_file, wrapper, controls, source_directory="collections/list/take_default",
                mathlib_module=module, axiom_dependencies=axioms, replay=False)


def padded_prefix_ports():
    source = ("MathlibListTakeD", "Mathlib.Data.List.TakeDrop")
    yield list_prefix_port(source, "takeD_length", "paddedLength", "take_d_length", [
        ("length::<T>(take_d::<T>(n, xs, pad)), n)", "length::<T>(take_d::<T>(n, xs, pad)), length::<T>(xs))"),
        ("take_d_length::<T>(prev, tail_of::<T>(xs), pad);", ""),
    ], ())
    yield list_prefix_port(source, "takeD_left", "paddedLeft", "take_d_left", [
        ("take_d::<T>(length::<T>(xs), append::<T>(xs, ys), pad), xs)",
         "take_d::<T>(length::<T>(xs), append::<T>(xs, ys), pad), ys)"),
        ("take_d_left::<T>(tail, ys, pad);", ""),
    ], ("propext",))
    signature = "public machine take_d_eq_take<T>(prefix: List<T>, suffix: List<T>, pad: T)"
    statement = (signature + "\nensures |proof|::Identity::<List<T>>(\n"
                 "    take_d::<T>(length::<T>(prefix), append::<T>(prefix, suffix), pad),\n"
                 "    take::<T>(length::<T>(prefix), append::<T>(prefix, suffix)))")
    unconstrained = statement.replace("pad: T)", "pad: T, n: Nat)").replace("length::<T>(prefix)", "n")
    yield list_prefix_port(source, "takeD_eq_take", "paddedEqTake", "take_d_eq_take", [
        (statement, statement.replace("take::<T>(length::<T>(prefix)", "take::<T>(length::<T>(suffix)")),
        (statement, unconstrained),
        ("    take_d_left::<T>(prefix, suffix, pad);\n", ""),
        ("    take_left::<T>(prefix, suffix);\n", ""),
    ], ())


def list_boolean_quantifier_ports():
    def change(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves the stated Identity"))
    scan = change("test_cons", "stamp::<A>(decide(a), a, test::<A>(decide, xs)))",
                  "stamp::<A>(negate::<A>(decide(a)), a, test::<A>(decide, xs)))")
    witness = change("find_pass", "head_pass::<A>(first_pass::<A>(xs))", "head_pass::<A>(xs)")
    original_list = change("recover_input", "append::<A>(before_pass::<A>(xs), first_pass::<A>(xs)), xs",
                           "first_pass::<A>(xs), xs")
    found = change("pass_found", "some_pass::<A>(passed_at::<A>(p)), yes::<A>()",
                   "some_pass::<A>(failed_at::<A>(p)), yes::<A>()")
    missed = change("failed_member", "all_pass::<A>(failed_at::<A>(p)), no::<A>()",
                    "all_pass::<A>(passed_at::<A>(p)), no::<A>()")
    no_failure = change("all_without_failure", "negate::<A>(some_pass::<A>(invert::<A>(xs)))",
                 "some_pass::<A>(invert::<A>(xs))")
    for name, wrapper, controls in [
        ("all_iff_forall_prop", "allForall", [scan, no_failure, missed, witness, original_list]),
        ("any_iff_exists_prop", "anyExists", [scan, witness, original_list, found]),
        ("any_of_mem", "anyOfMember", [scan, found]),
    ]:
        yield Port("List." + name, "MathlibListBooleanQuantifiers", "ListBooleanQuantifiers." + wrapper,
                   controls, mathlib_module="Mathlib.Data.Bool.AllAny", source_directory="collections/list/map",
                   source_name="quantifiers.omg", source_dependencies=("law.omg",),
                   axiom_dependencies=("propext", "Quot.sound"), replay=False)


def list_fold_duality_ports():
    def false(machine, old, new):
        return NegativeControl(old, new, (f"mathematical declaration `{machine}`", "TypeMismatch"))
    def port(name, theorem, source, checks):
        group = {"fold_reverse.omg": ("law.omg", "folds.omg"), "folds.omg": ("law.omg",),
                 "fold_duality.omg": ("law.omg", "folds.omg", "fold_fusion.omg")}
        axioms = ("propext", "Quot.sound") if theorem == "reverse" else ("propext",)
        return Port("List." + name, "MathlibListFoldDuality", "ListFoldDuality." + theorem, checks,
                    mathlib_module="Mathlib.Data.List.Fold", source_directory="collections/list/map", source_name=source,
                    source_dependencies=group[source], axiom_dependencies=axioms, replay=False)
    last = ", reverse_from::<A>(xs,|seq|::nil::<A>())) ="
    yield port("foldl_cons_nil", "reverse", "fold_reverse.omg", [
        false("reverse_fold", last, ", xs) ="),
        false("reverse_fold", last, ", reverse_from::<A>(xs,xs)) =")])
    assoc = "eq(f(f(a,b),c),f(a,f(b,c)))"
    def need_assoc(machine, rest):
        return false(machine, assoc + rest, "eq(f(f(a,b),c),f(f(a,b),c))" + rest)
    result = "eq(f(foldl::<A,A>(f,a,xs),b), f(a,foldr::<A,A>(f,b,xs))) ="
    yield port("foldl1_eq_foldr1", "associative", "folds.omg", [
        need_assoc("associative_fold", ",\n    induction:"),
        false("associative_fold", result, result.replace("f(a,foldr", "f(b,foldr"))])
    for name, theorem, machine, law, correct, changed in [
        ("foldl_eq_foldr_of_commute", "central", "central_accumulator", "central", "eq(f(b,x), f(x,b))", "eq(f(b,x), f(b,x))"),
        ("foldl_eq_foldr", "commutative", "commutative_fold", "comm", "eq(f(a,b), f(b,a))", "eq(f(a,b), f(a,b))"),
    ]:
        yield port(name, theorem, "fold_duality.omg", [
            need_assoc(machine, ",\n    b: A,\n    " + law + ":"),
            false(machine, correct + ",\n    induction:", changed + ",\n    induction:")])
    right_law = "eq(L(L(b,a),h), L(L(b,h),a))"
    left_law = "eq(R(a,R(h,b)), R(h,R(a,b)))"
    suffix = ",\n    a: A,\n    b: B,\n    h: A"
    right = false("right_actions", right_law + suffix, right_law.replace("L(L(b,h),a)", "L(L(b,a),h)") + suffix)
    left = false("left_actions", left_law + suffix, left_law.replace("R(h,R(a,b))", "R(a,R(h,b))") + suffix)
    for name, theorem, machine, law, before, after in [
        ("foldl_cons_eq_apply_foldl", "leftCons", "left_cons", right, "L(|folds|::foldl::<A,B>(L,b,xs),a)", "|folds|::foldl::<A,B>(L,b,xs)"),
        ("foldr_cons_eq_foldr_apply", "rightCons", "right_cons", left, "|folds|::foldr::<A,B>(R,R(a,b),xs)", "|folds|::foldr::<A,B>(R,b,xs)"),
        ("foldl_flip_eq_foldr", "leftFlipped", "left_duality", left, "|folds|::foldr::<A,B>(R,b,xs)", "b"),
        ("foldr_flip_eq_foldl", "rightFlipped", "right_duality", right, "|folds|::foldl::<A,B>(L,b,xs)", "b"),
    ]:
        yield port(name, theorem, "fold_duality.omg", [law, false(machine, ", " + before + ") =", ", " + after + ") =")])


def list_map_ports():
    def equation(name, original, replacement, axioms=(), case=None, arguments=None):
        refusal = f"cannot prove ensures contract for `{name}`"
        if case:
            refusal += f" in the case `{case}`"
        controls = [NegativeControl(original, replacement, (refusal, "no available equality proves the stated Identity"))]
        if arguments:
            call = f"{name}::<{arguments}>(tail);"
            controls.extend((
                NegativeControl(call, "", (f"cannot prove ensures contract for `{name}` in the case `Cons`",)),
                NegativeControl(call, call.replace("(tail)", "(xs)"), ("not a field of the dispatched case",)),
            ))
        return Port(f"List.{name}", "ListMap", f"ListMap.{name}", controls,
                    source_directory="collections/list/map", axiom_dependencies=axioms, replay=False)

    yield equation(
        "map_nil",
        "(f: A -> B) -> |proof|::Identity::<List<B>>(\n        map::<A, B>(f, nil::<A>()),\n        nil::<B>());",
        "(f: A -> B) -> (ys: List<B>) -> |proof|::Identity::<List<B>>(\n        map::<A, B>(f, nil::<A>()),\n        ys);",
    )
    yield equation("map_cons", "        cons::<B>(f(a), map::<A, B>(f, xs)));", "        map::<A, B>(f, xs));")
    yield equation("map_append", "        append::<B>(map::<A, B>(f, xs), map::<A, B>(f, ys)));",
                   "        map::<A, B>(f, xs));", ("propext",), case="Nil", arguments="u, v, A, B")
    yield equation("map_id", "        xs);", "        nil::<A>());", ("propext", "Quot.sound"), case="Cons", arguments="u, A")
    yield equation("map_map", "        map::<A, C>(compose::<A, B, C>(g, f), xs));",
                   "        nil::<C>());", ("propext",), case="Cons", arguments="u, v, w, A, B, C")


def list_map_consumer_ports():
    mapped = "|list|::map::<A, B>(f, xs)"
    for name, machine, wrapper, expected, wrong, case, axioms in [
        ("map_singleton", "map_singleton", "mapSingleton", "singleton::<B>(f(a))", "|list|::nil::<B>()", None, ()),
        ("head?_map", "head_map", "headMap", "map_optional::<A, B>(f, head_optional::<A>(xs))",
         "|opt|::Optional::None", "Cons", ()),
        ("map_tail?", "map_tail_optional", "mapTailOptional", f"tail_optional::<B>({mapped})",
         "|opt|::Optional::None", "Cons", ()),
        ("map_tail", "map_tail", "mapTail", f"tail::<B>({mapped})", mapped, "Cons", ("propext",)),
        ("map_concat", "map_concat", "mapConcat", f"concat::<B>({mapped}, f(a))", mapped, "Nil", ("propext",)),
    ]:
        refusal = f"cannot prove ensures contract for `{machine}`"
        wrong_result = refusal if not case else f"{refusal} in the case `{case}`"
        controls = [NegativeControl(f"        {expected});", f"        {wrong});",
                                    (wrong_result, "no available equality proves the stated Identity"))]
        if case:
            start = f"ensures {machine}_statement::<A, B>(xs)\n{{\n    transition xs {{\n"
            empty = "        |list|::List::Nil -> {},\n"
            controls.append(NegativeControl(start + empty, start, ("match over `List` does not cover `List::Nil`",)))
        if machine == "map_concat":
            citation = "map_concat::<u, v, A, B>(tail);"
            controls.extend((
                NegativeControl(citation, "", (f"{refusal} in the case `Cons`",)),
                NegativeControl(citation, citation.replace("(tail)", "(xs)"), ("not a field of the dispatched case",)),
            ))
        yield Port(f"List.{name}", "ListMap", f"ListMap.{wrapper}", controls, source_directory="collections/list/map",
                   source_name="consumers.omg", source_dependencies=("law.omg",), axiom_dependencies=axioms,
                   replay=False)


def list_flatten_ports():
    def law(name, wrapper, changes, axioms=("propext",)):
        controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{name}`",))
                    for before, after in changes]
        return Port(f"List.{name}", "ListFlatten", wrapper, controls, source_directory="collections/list/flatten",
                    axiom_dependencies=axioms, replay=False)

    yield law("flatten_nil", "flattenNil", [
        ("Identity::<List<T>>(flatten::<T>(empty_list::<List<T>>()), empty_list::<T>())",
         "Identity::<List<List<T>>>(flatten::<List<T>>(empty_list::<List<List<T>>>()), "
         "singleton::<List<T>>(empty_list::<T>()))"),
    ], ())
    yield law("flatten_cons", "flattenCons", [
        ("tail: rows }), append::<T>(row, flatten::<T>(rows))",
         "tail: rows }), append::<T>(flatten::<T>(rows), row)"),
    ], ())
    yield law("flatten_singleton", "flattenSingleton", [
        ("singleton::<List<T>>(row)), row)", "singleton::<List<T>>(row)), append::<T>(row, row))"),
        ("    append_nil::<T>(row);\n", ""),
    ])
    yield law("flatten_append", "flattenAppend", [
        ("append::<T>(flatten::<T>(left), flatten::<T>(right))",
         "append::<T>(flatten::<T>(right), flatten::<T>(left))"),
        ("        flatten_append::<T>(tail, right);\n", ""),
        ("        append_assoc::<T>(head, flatten::<T>(tail), flatten::<T>(right));\n", ""),
    ])
    yield law("flatten_concat", "flattenConcat", [
        ("append::<T>(flatten::<T>(rows), last))", "flatten::<T>(rows))"),
        ("    flatten_append::<T>(rows, singleton::<List<T>>(last));\n", ""),
        ("    flatten_singleton::<T>(last);\n", ""),
    ])
    yield law("flatten_flatten", "flattenFlatten", [
        ("flatten::<T>(map_flatten::<T>(stacks)))", "empty_list::<T>())"),
        ("        flatten_append::<T>(head, flatten::<List<T>>(tail));\n", ""),
        ("        flatten_flatten::<T>(tail);\n", ""),
    ])


def list_slice_ports():
    core = ("ListSlices", "")
    mathlib = ("MathlibListSlices", "Mathlib.Data.List.TakeDrop")
    yield list_prefix_port(core, "drop_drop", "dropDrop", "drop_drop", [
        ("drop_count::<T>(j, xs)), drop_count::<T>(plus(j, i), xs)",
         "drop_count::<T>(j, xs)), drop_count::<T>(j, xs)"),
        ("drop_drop::<T>(i, prev, tail_of::<T>(xs));", ""),
    ], ("propext",))
    yield list_prefix_port(core, "take_append_drop", "takeAppendDrop", "take_append_drop", [
        ("take::<T>(n, xs), drop_count::<T>(n, xs)), xs)",
         "take::<T>(n, xs), drop_count::<T>(n, xs)), drop_count::<T>(n, xs))"),
        ("take_append_drop::<T>(prev, tail);", ""),
    ], ())
    yield list_prefix_port(core, "take_append_length", "takeAppendLength", "take_left", [
        ("take::<T>(length::<T>(xs), append::<T>(xs, ys)), xs)",
         "take::<T>(length::<T>(xs), append::<T>(xs, ys)), ys)"),
        ("take_left::<T>(tail, ys);", ""),
    ], ("propext",))
    yield list_prefix_port(core, "drop_append_length", "dropAppendLength", "drop_append_length", [
        ("drop_count::<T>(length::<T>(xs), append::<T>(xs, ys)), ys)",
         "drop_count::<T>(length::<T>(xs), append::<T>(xs, ys)), xs)"),
        ("drop_append_length::<T>(tail, ys);", ""),
    ], ("propext", "Quot.sound"))
    yield list_prefix_port(core, "drop_length_add_append", "dropLengthAddAppend", "drop_length_add_append", [
        ("plus(length::<T>(xs), i), append::<T>(xs, ys)), drop_count::<T>(i, ys)",
         "plus(length::<T>(xs), i), append::<T>(xs, ys)), ys"),
        ("    drop_drop::<T>(i, length::<T>(xs), append::<T>(xs, ys));\n", ""),
        ("    drop_append_length::<T>(xs, ys);\n", ""),
    ], ("propext", "Quot.sound"))
    yield list_prefix_port(core, "tail_drop", "tailDrop", "tail_drop", [
        ("drop_count::<T>(Nat::Succ { prev: n }, xs))", "drop_count::<T>(n, xs))"),
        ("tail_drop_comm::<T>(xs, n);", ""),
    ], ("propext",))
    yield list_prefix_port(mathlib, "drop_take_append_drop", "dropTakeAppendDrop", "drop_take_append_drop", [
        ("drop_count::<T>(plus(m, n), xs)), drop_count::<T>(m, xs)", "drop_count::<T>(plus(m, n), xs)), xs"),
        ("    drop_drop::<T>(n, m, xs);\n", ""),
        ("    take_append_drop::<T>(n, drop_count::<T>(m, xs));\n", ""),
    ], ("propext",))
    yield list_prefix_port(mathlib, "tail_drop_eq_drop_tail", "tailDropComm", "tail_drop_comm", [
        ("tail_of::<T>(drop_count::<T>(n, xs)), drop_count::<T>(n, tail_of::<T>(xs))",
         "tail_of::<T>(drop_count::<T>(n, xs)), drop_count::<T>(n, xs)"),
        ("tail_drop_comm::<T>(tail_of::<T>(xs), prev);", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))


def list_interval_port(name, wrapper, controls, axioms=("propext",)):
    return Port(f"List.Ico.{name}", "MathlibListIntervals", wrapper, controls,
                source_directory="collections/list/ico", mathlib_module="Mathlib.Data.List.Intervals",
                axiom_dependencies=axioms, replay=False)


def interval_ports():
    zero = "Nat::Zero"
    empty = "ensures |proof|::Identity::<NatList>(ico(n, m), NatList::Nil)"
    eq_zero = f"|proof|::Identity::<Nat>(sub(m, n), {zero})"
    eq_empty = "|proof|::Identity::<NatList>(ico(n, m), NatList::Nil)"
    le_left = "|proof|::Identity::<Nat>(m, plus(n, a))"
    le_right = "|proof|::Identity::<Nat>(l, plus(m, b))"
    nil_false = interval_control("eq_nil_of_le", empty, empty.replace("NatList::Nil", "NatList::Cons { head: n, tail: NatList::Nil }"))
    nil_premise = interval_control("eq_nil_of_le", f"requires {eq_zero}\n", "")
    yield list_interval_port("eq_nil_of_le", "intervalNilOfLe", [nil_false, nil_premise])
    # The reverse implication is the preceding eq_nil_of_le machine.
    yield list_interval_port("eq_empty_iff", "intervalEmptyIff", [
        interval_control("le_of_empty", "ensures " + eq_zero, "ensures " + eq_zero.replace(zero, "Nat::Succ { prev: Nat::Zero }")),
        interval_control("le_of_empty", f"requires {eq_empty}\n", ""), nil_false, nil_premise,
    ])
    yield list_interval_port("eq_cons", "intervalCons", [
        interval_control("eq_cons", "head: n, tail: ico(", "head: m, tail: ico("),
        interval_control("eq_cons", "requires |proof|::Identity::<Nat>(sub(m, n), Nat::Succ { prev: sub(m, Nat::Succ { prev: n }) })\n", ""),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("pred_singleton", "intervalPredSingleton", [
        interval_control("pred_singleton", "head: pred(m),", "head: m,"),
        interval_control("pred_singleton", "requires |proof|::Identity::<Nat>(Nat::Succ { prev: pred(m) }, m)\n", ""),
    ])
    yield list_interval_port("append_consecutive", "intervalAppend", [
        interval_control("append_consecutive", "append(ico(n, m), ico(m, l)), ico(n, l)", "append(ico(n, m), ico(m, l)), ico(n, m)"),
        interval_control("append_consecutive", f"requires {le_left}, {le_right}", f"requires {le_right}"),
        interval_control("append_consecutive", f"requires {le_left}, {le_right}", f"requires {le_left}"),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("succ_top", "intervalSuccTop", [
        interval_control("succ_top", "append(ico(n, m), NatList::Cons { head: m,", "append(ico(n, m), NatList::Cons { head: n,"),
        interval_control("succ_top", f"requires {le_left}\n", "",
                         "a cited law's premise is not established at its citation"),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("zero_bot", "intervalZeroBot", [
        interval_control("zero_bot", "ico(Nat::Zero, n), range_from(Nat::Zero, n))",
                         "ico(Nat::Zero, n), range_from(Nat::Zero, Nat::Succ { prev: n }))"),
        interval_control("zero_bot", "ico(Nat::Zero, n), range_from(Nat::Zero, n))",
                         "ico(Nat::Zero, n), range_from(Nat::Succ { prev: Nat::Zero }, n))"),
    ], axioms=())
    add_result = "shift(ico(n, m), k, Nat::Zero), ico(plus(n, k), plus(m, k))"
    yield list_interval_port("map_add", "intervalMapAdd", [
        interval_control("map_add", add_result, add_result.replace("plus(n, k)", "n")),
        interval_control("map_add", add_result, add_result.replace("plus(m, k)", "m")),
        interval_control("shift_roundtrip", "    ico_map_add(n, m, k);\n", ""),
    ])
    sub_result = "shift(ico(n, m), Nat::Zero, k), ico(sub(n, k), sub(m, k))"
    yield list_interval_port("map_sub", "intervalMapSub", [
        interval_control("map_sub", sub_result, sub_result.replace("sub(n, k)", "n")),
        interval_control("map_sub", sub_result, sub_result.replace("sub(m, k)", "m")),
        interval_control("map_sub", "requires |proof|::Identity::<Nat>(n, plus(k, d))\n", ""),
        interval_control("shift_roundtrip", "    ico_map_sub(plus(n, k), plus(m, k), k, n);\n", ""),
    ], axioms=("propext", "Quot.sound"))


PORTS = (
    Port(
        "List.append_nil", "ListAppendNil", "listAppendNilType",
        [
            NegativeControl("append::<T>(xs, List::Nil), xs", "append::<T>(xs, xs), xs", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
            NegativeControl("append_nil::<T>(tail);", "", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
        ],
        source_directory="collections/list/append_nil",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.append_assoc", "ListAppendAssoc", "listAppendAssocType",
        [
            NegativeControl(
                "append::<T>(xs, append::<T>(ys, zs))", "append::<T>(xs, append::<T>(zs, ys))",
                ("cannot prove ensures contract for `append_assoc` in the case", "::Nil`"),
            ),
            NegativeControl("append_assoc::<T>(tail, ys, zs);", "", (
                "cannot prove ensures contract for `append_assoc` in the case", "::Cons`",
            )),
        ],
        source_directory="collections/list/append_assoc",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    list_interval_port("length", "intervalLength", [
        interval_control("length", "length(ico(n, m)), sub(m, n))", "length(ico(n, m)), m)"),
        interval_control("length", "    range_length(n, sub(m, n));\n", ""),
    ]),
    list_interval_port("self_empty", "intervalSelfEmpty", [
        interval_control("self_empty", "ico(n, n), NatList::Nil)", "ico(n, n), NatList::Cons { head: n, tail: NatList::Nil })"),
        interval_control("self_empty", "    sub_self(n);\n", ""),
    ]),
    list_interval_port("succ_singleton", "intervalSuccSingleton", [
        interval_control("succ_singleton", "ico(n, Nat::Succ { prev: n }), NatList::Cons { head: n,",
                         "ico(n, Nat::Succ { prev: n }), NatList::Cons { head: Nat::Succ { prev: n },"),
        interval_control("succ_singleton", "    sub_succ_self(n);\n", ""),
    ]),
    *interval_ports(),
    *padded_prefix_ports(),
    *list_slice_ports(),
    *list_flatten_ports(),
    *list_boolean_quantifier_ports(),
    *list_fold_duality_ports(),
    *list_map_ports(),
    *list_map_consumer_ports(),
    Port(
        "List.replicate_add", "MathlibListReplicateAdd", "mathlibListReplicateAddType",
        [
            NegativeControl(
                "append::<T>(replicate::<T>(m, value), replicate::<T>(n, value))",
                "append::<T>(replicate::<T>(m, value), replicate::<T>(m, value))",
                ("cannot prove ensures contract for `replicate_add` in the case", "::Zero`"),
            ),
            NegativeControl("zero_add(n);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Zero`",
            )),
            NegativeControl("succ_add(prev, n);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Succ`",
            )),
            NegativeControl("replicate_add::<T>(prev, n, value);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Succ`",
            )),
        ],
        axiom_dependencies=("propext",),
        source_directory="collections/list/replicate_add",
        mathlib_module="Mathlib.Data.List.Basic",
        replay=False,
    ),
    Port(
        "List.length_append", "ListLengthAppend", "listLengthAppendType",
        [
            NegativeControl(
                "add(length::<T>(xs), length::<T>(ys)))",
                "Nat::Succ { prev: add(length::<T>(xs), length::<T>(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case", "::Nil`"),
            ),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Nil`",
            )),
            NegativeControl("length_append::<T>(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
        ],
        source_directory="collections/list/length_append",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.length_append.Bool", "ListLengthAppend", "listLengthAppendBool",
        [
            NegativeControl(
                "add(length(xs), length(ys)))", "Nat::Succ { prev: add(length(xs), length(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case `List::Nil`",),
            ),
            NegativeControl("zero_add(length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Nil`",
            )),
            NegativeControl("length_append(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
            NegativeControl("succ_add(length(tail), length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
        ],
        source_directory="collections/list/length_append_bool",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.length_reverse", "ListLengthReverse", "listLengthReverseType",
        [
            NegativeControl(
                "length::<T>(reverse::<T>(xs)), length::<T>(xs)",
                "length::<T>(reverse::<T>(xs)), Nat::Succ { prev: length::<T>(xs) }",
                ("cannot prove ensures contract for `length_reverse`", "no available equality"),
            ),
            NegativeControl("length_reverse_aux::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `length_reverse`", "no available equality",
            )),
            NegativeControl("length_reverse_aux::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Nil`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
        ],
        source_directory="collections/list/length_reverse",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_append", "ListReverseAppend", "listReverseAppendType",
        [
            NegativeControl(
                "append::<T>(reverse::<T>(ys), reverse::<T>(xs))",
                "append::<T>(reverse::<T>(xs), reverse::<T>(ys))",
                ("cannot prove ensures contract for `reverse_append`", "no available equality"),
            ),
            NegativeControl("aux_inputs::<T>(tail, ys, List::Cons { head: head, tail: acc });", "", (
                "cannot prove ensures contract for `aux_inputs` in the case", "::Cons`",
            )),
            NegativeControl("aux_suffix::<T>(tail, List::Cons { head: head, tail: acc }, suffix);", "", (
                "cannot prove ensures contract for `aux_suffix` in the case", "::Cons`",
            )),
            NegativeControl("aux_inputs::<T>(xs, ys, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
            NegativeControl("aux_suffix::<T>(ys, List::Nil, reverse::<T>(xs));", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_append",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverseAux_eq_append", "ListReverseLaws", "listReverseAuxEqAppend",
        [
            NegativeControl("aux_suffix::<T>(xs, List::Nil, ys);", "", (
                "cannot prove ensures contract for `reverse_aux_eq_append`", "no available equality",
            )),
            NegativeControl("aux_suffix::<T>(tail, List::Cons { head: head, tail: acc }, suffix);", "", (
                "cannot prove ensures contract for `aux_suffix` in the case", "::Cons`",
            )),
        ],
        source_directory="collections/list/reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_cons", "ListReverseLaws", "listReverseCons",
        [
            NegativeControl("append::<T>(reverse::<T>(xs), List::Cons { head: a, tail: List::Nil })",
                            "List::Cons { head: a, tail: reverse::<T>(xs) }", (
                "cannot prove ensures contract for `reverse_cons`", "no available equality",
            )),
            NegativeControl("reverse_aux_eq_append::<T>(xs, List::Cons { head: a, tail: List::Nil });", "", (
                "cannot prove ensures contract for `reverse_cons`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_singleton", "ListReverseLaws", "listReverseSingleton",
        [
            NegativeControl("reverse::<T>(List::Cons { head: a, tail: List::Nil }), List::Cons { head: a, tail: List::Nil }",
                            "reverse::<T>(List::Cons { head: a, tail: List::Nil }), List::Cons { head: a, tail: List::Cons { head: a, tail: List::Nil } }", (
                "cannot prove ensures contract for `reverse_singleton`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_concat", "ListReverseLaws", "listReverseConcat",
        [
            NegativeControl("List::Cons { head: a, tail: reverse::<T>(xs) })",
                            "List::Cons { head: a, tail: xs })", (
                "cannot prove ensures contract for `reverse_concat`", "no available equality",
            )),
            NegativeControl("aux_inputs::<T>(xs, List::Cons { head: a, tail: List::Nil }, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_concat`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverseAux_reverseAux_nil", "ListReverseLaws", "listReverseAuxReverseAuxNil",
        [
            NegativeControl("reverse_aux::<T>(ys, xs))", "reverse_aux::<T>(xs, ys))", (
                "cannot prove ensures contract for `aux_twice`", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice` in the case", "::Cons`",
            )),
        ],
        source_directory="collections/list/reverse_reverse", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_nil", "ListReverseLaws", "listReverseNil",
        [
            NegativeControl(
                "reverse_nil<T>()\nensures |proof|::Identity::<List<T>>(reverse::<T>(nil::<T>()), nil::<T>())",
                "reverse_nil<T>(ys: List<T>)\nensures |proof|::Identity::<List<T>>(reverse::<T>(nil::<T>()), ys)",
                ("cannot prove ensures contract for `reverse_nil`", "no available equality"),
            ),
        ],
        source_directory="collections/list/reverse_laws", replay=False,
    ),
    Port(
        "List.reverse_reverse", "ListReverseReverse", "listReverseReverseType",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice`", "::Cons", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_reverse",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.instances", "ListReverseReverse", "listReverseReverseInstances",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice", "::Cons", "no available equality",
            )),
            NegativeControl("reverse::<bool>(reverse::<bool>(xs)), xs", "reverse::<bool>(xs), xs", (
                "cannot prove ensures contract for `demand_bool`", "no available equality",
            )),
            NegativeControl("reverse::<u64>(reverse::<u64>(xs)), xs", "reverse::<u64>(xs), xs", (
                "cannot prove ensures contract for `demand_u64`", "no available equality",
            )),
        ],
        source_directory="collections/list/reverse_reverse_instances",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.UInt64", "ListReverseReverse", "listReverseReverseUInt64",
        [
            NegativeControl("reverse(reverse(xs)), xs", "reverse(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("aux_twice(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice` in the case", "::Cons",
                "no available equality proves the stated Identity",
            )),
        ],
        source_directory="collections/list/reverse_reverse_uint64",
        axiom_dependencies=("propext",),
        replay=False,
    ),
)
