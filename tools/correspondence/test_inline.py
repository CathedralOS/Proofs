"""Inlining must preserve the exported interfaces and helper applications."""
import unittest

from dependent import FOUNDATION, parse_omega, render
from inline import compact


class InlineTest(unittest.TestCase):
    def test_partial_as_argument_then_applied(self):
        program = parse_omega(FOUNDATION + """
let run<v: |proof|::Level>(P: |proof|::Strict<v>, f: P -> P, a: P): P = f(a);
let pick<v: |proof|::Level>(P: |proof|::Strict<v>, a: P, b: P): P = a;
public let first<v: |proof|::Level>(P: |proof|::Strict<v>, x: P, y: P): P =
    run::<v>(P, pick::<v>(P, x), y);
""")
        result, = compact(program)
        self.assertEqual(result.signature, program[-1].signature)
        self.assertEqual(result.body.head, "x")
        self.assertEqual(result.body.args, ())

    def test_partial_application_must_retain_its_helper(self):
        program = parse_omega(FOUNDATION + """
let pick<v: |proof|::Level>(P: |proof|::Strict<v>, a: P, b: P): P = a;
public let first<v: |proof|::Level>(P: |proof|::Strict<v>, x: P): P -> P =
    pick::<v>(P, x);
""")
        self.assertEqual(compact(program), program)

    def test_carrier_arguments_follow_the_caller(self):
        program = parse_omega(FOUNDATION + """
let id<u: |proof|::Level, A: |proof|::Type<u>>(a: A): A = a;
let helper<u: |proof|::Level, B: |proof|::Type<u>>(b: B): B = id::<B>(b);
public let result<u: |proof|::Level, C: |proof|::Type<u>>(x: C): C = helper::<C>(x);
""")
        reduced = compact(program, keep=("id",))
        self.assertEqual(len(reduced), 2)
        self.assertIn("id::<C>(x)", render(reduced, False))
        self.assertEqual(compact(reduced, keep=("id",)), reduced)
        with self.assertRaises(ValueError):
            compact(program, keep=("absent",))
