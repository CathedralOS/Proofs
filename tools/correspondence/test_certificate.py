"""The certificate renderer accepts only a scoped, level-separated fragment."""
import unittest

from certificate import definitions, saved_module
from dependent import parse_omega, render
from module_replay import target_rows


def definition(index, levels, ty, body):
    return {"index": index, "levels": levels, "type": ty, "body": body}


class CertificateTest(unittest.TestCase):
    def test_reverse_indices_and_helper_levels(self):
        # Two parameters. The outer carrier's index increases under the inner binder.
        outer, inner = ["type", 1], ["type", 0]
        ty = ["pi", outer, ["pi", inner, ["type", 1]]]
        proof = ["lambda", outer, ["lambda", inner, ["var", 1]]]
        text = saved_module([definition(4, 2, ty, proof),
                             definition(5, 2, ["pi", inner, ["pi", outer, inner]],
                                        ["const", 4, [1, 0]])])
        self.assertIn("(fun (v0 : (Type u1)) => (fun (v1 : (Type u0)) => v0))", text)
        self.assertIn("d4.{u1, u0}", text)

    def test_no_unreviewed_terms(self):
        for invalid, reason in [
            (["const", 4, [0]], "unknown helper"),
            (["strict", 1], "unknown level"),
            (["var", 0], "unbound variable"),
            (["axiom", 0], "unsupported node"),
            (["type", 0], "separate"),
        ]:
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, reason):
                saved_module([definition(4, 1, ["strict", 0], invalid)])

    def test_no_silent_level_loss(self):
        first = definition(4, 1, ["strict", 0], ["strict", 0])
        for subst, reason in [([], "arity"), ([1], "unknown level"), ([0], "separate")]:
            with self.subTest(subst=subst), self.assertRaisesRegex(ValueError, reason):
                saved_module([first, definition(5, 1, ["type", 0], ["const", 4, subst])])

    def test_reject_an_empty_or_reordered_slice(self):
        with self.assertRaisesRegex(ValueError, "missing root"):
            saved_module([])
        first = definition(4, 1, ["strict", 0], ["strict", 0])
        with self.assertRaisesRegex(ValueError, "ordered declaration"):
            saved_module([first, first])

    def test_extract_just_the_saved_prefix(self):
        example = definitions.EXAMPLES["impossible"]
        prefix = parse_omega(example.slice("impossible"))
        source, omitted, weaker, invalid = example.variants("impossible")
        self.assertEqual([d.signature.name for d in prefix], ["separate", "cancel", "impossible"])
        self.assertEqual(prefix, parse_omega(source)[:3])
        self.assertEqual(parse_omega(omitted), prefix[:2])
        self.assertEqual(parse_omega(weaker)[:2], prefix[:2])
        self.assertNotEqual(parse_omega(weaker)[2].signature, prefix[2].signature)
        self.assertEqual(parse_omega(invalid)[3:], parse_omega(source)[3:])

    def test_independent_target_uses_only_reachable_proofs(self):
        atom = ["strict", 0]
        rows = [definition(4, 1, atom, atom), definition(5, 1, atom, atom),
                definition(6, 1, atom, ["const", 4, [0]]),
                definition(7, 1, ["pi", ["const", 6, [0]], atom], atom)]
        names = ["first", "other", "through_body", "through_type"]
        self.assertEqual(target_rows(rows, names, "other"), [rows[1]])
        self.assertEqual(target_rows(rows, names, "through_type"), [rows[0], *rows[2:]])
        with self.assertRaisesRegex(ValueError, "earlier helpers"):
            target_rows(rows[1:], names[1:], "through_body")
        with self.assertRaisesRegex(ValueError, "one named declaration"):
            target_rows(rows, names, "missing")

    def test_each_receiver_slice_matches_a_unique_translated_block(self):
        for name, example in definitions.EXAMPLES.items():
            with self.subTest(name=name):
                prefix = parse_omega(example.slice(name))
                source, _, _, _ = example.variants(name)
                self.assertEqual(prefix[-1].signature.name, name)
                module = render(parse_omega(source), True)
                body = render(prefix, True).split("namespace Transported", 1)[1].rsplit("end Transported", 1)[0]
                self.assertEqual(module.count(body), 1)
