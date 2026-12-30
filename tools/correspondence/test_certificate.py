"""The certificate renderer accepts only a scoped, level-separated fragment."""
import unittest

from certificate import saved_module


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
