"""Check projection of the pinned data record or emit a native upstream adapter."""
if __package__:
    from .replay import HERE, ADMISSIBLE, EXISTS, FIELDS, lines
else:
    from replay import HERE, ADMISSIBLE, EXISTS, FIELDS, lines
from estimate.premises import scales
from inputs import hypothesis

RECORD = HERE / "record"
SUMS = "New/Reduction/PrimeSums"


def record():
    # Keep all fields. Write the two rings of integers, the root discriminant
    # and the fixed lower bound through the explicit parameter F.
    body = (lines(ADMISSIBLE, 77, 165)
            .replace("(P : Parameters) where", "(P : Parameters) [F : Construction.Fields] where")
            .replace("𝓞 P.K", "F.base P")
            .replace("𝓞 (P.E towerExp)", "F.extension P towerExp")
            .replace("P.constantBound", "F.context.bound P")
            .replace("P.logLevelMin towerExp", "P.logLevelMin (F.discr P towerExp) towerExp"))
    return "\n\n".join([
        "noncomputable section\nopen Set Real New",
        (RECORD / "Fields.lean").read_text(), body,
        "namespace New.Data\nvariable [Construction.Fields] {P : Parameters} (D : Data P)",
        lines(ADMISSIBLE, 171, 178), lines(ADMISSIBLE, 188, 188),
        "protected abbrev Φ := P.Φ D.towerExp\nabbrev f := Fintype.card D.Φ",
        lines(ADMISSIBLE, 215, 222), lines(ADMISSIBLE, 238, 239), lines(ADMISSIBLE, 251, 252),
        "open Nat in\n" + lines("New/Reduction/Data/Magnitudes", 87, 88),
        "open Nat", lines("New/Reduction/Data/Magnitudes", 92, 116),
        (RECORD / "Limits.lean").read_text(), "end New.Data\nend"
    ])


def counts():
    return "\n\n".join([
        "noncomputable section\nopen ZMod Finset",
        (RECORD / "Counts.lean").read_text(),
        "namespace New.Parameters\nvariable {P : Parameters} {s : ℕ}",
        lines(FIELDS, 362, 367),
        "  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (NeZero.pos P.q₀))",
        "  rw [← P.numInfPlaces_E s]",
        "  simpa [h_index, Fintype.card_subtype] using (P.placeClass h_dvd).ker.card_mul_index",
        "variable (P) in\n" + lines(FIELDS, 136, 139),
        "variable (P) in\n" + lines(FIELDS, 436, 451),
        lines(FIELDS, 457, 468).replace("coe_int_isUnit_iff_isCoprime", "isUnit_intCast_iff_isCoprime"),
        "end New.Parameters\nend",
    ])


def sums():
    core = lines(SUMS, 79, 182)
    for old, new in [
        ("exact numInfPlaces_E", "exact P.numInfPlaces_E"),
        ("D.le_of_hasLogBound", "D.x₁_le_a"),
        ("D.logX) D.x₁_le_a", "D.logX) D.x_le_a"),
        ("(HasLogBound.pos D).ne']", "D.a_pos.ne', exp_ne_zero]"),
        ("exact (HasLogBound.pos D).ne'", "exact_mod_cast Fintype.card_pos.ne_zero"),
    ]:
        core = core.replace(old, new)
    return "\n\n".join([
        "noncomputable section\nopen Finset Complex Nat\nnamespace New",
        "variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]",
        lines("New/Reduction/Zeros/PrimeError", 198, 223),
        "end New\nend",
        lines(SUMS, 28, 56), "variable [Construction.Fields]", lines(SUMS, 57, 57),
        lines(SUMS, 68, 73), core, "end Data\nend New\nend",
    ])


def adapter(*, native=False):
    supply = hypothesis(lines(EXISTS, 898, 906), "eventually_exists_data")
    main = hypothesis(lines("New/Reduction/MainInequality", 87, 88), "star_inequality")
    return "\n\n".join([
        "section\nopen New Filter Real\nset_option linter.unusedVariables false",
        "" if native else "variable [Construction.Fields]",
        "def Projection.Supply : Prop := " + supply,
        "def Projection.Main : Prop := " + main,
        (RECORD / "Projection.lean").read_text(), "end",
    ])


def native():
    # The original project already defines towerDeg and q₁.
    _, projected = scales().split("namespace Estimate")
    return "\n\n".join([
        "import New.Reduction.Data.Existence\nimport New.Reduction.MainInequality",
        "noncomputable section\nopen Real Filter Set New\nnamespace Estimate" + projected,
        adapter(native=True),
        "theorem Projection.joint : Estimate.Existence Projection.Realized ∧ "
        "Estimate.Star Projection.Realized :=\n  ⟨Projection.available @New.eventually_exists_data, "
        "Projection.starBound @New.star_inequality⟩\n#print axioms Projection.joint",
    ])


def model(transport, *, systems=False):
    return "\n\n".join([
        "import Systems" if systems else "import Construction",
        transport, "set_option linter.concreteInstances false",
        record(), counts(), sums(), adapter(), (RECORD / "Realization.lean").read_text(),
        (RECORD / "Endpoints.lean").read_text() if systems else "",
    ])


if __name__ == "__main__":
    print(native())
