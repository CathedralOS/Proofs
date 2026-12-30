import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem norm_image (A : Type u) (B : Type v)
    (mul : A → A → A) (adj : A → A) (one : A)
    (times : B → B → B) (dagger : B → B) (unit : B) (image : A → B)
    (eq : A → A → Prop) (same : B → B → Prop)
    (chain : ∀ a b c, same a b → same b c → same a c)
    (left : ∀ a b c, same b c → same (times a b) (times a c))
    (convert : ∀ a b, eq a b → same (image a) (image b))
    (product : ∀ a b, same (times (image a) (image b)) (image (mul a b)))
    (star : ∀ a, same (dagger (image a)) (image (adj a)))
    (identity : same (image one) unit)
    (x : A) (norm : eq (mul x (adj x)) one) : same (times (image x) (dagger (image x))) unit :=
  chain _ _ _ (left _ _ _ (star x)) (chain _ _ _ (product x (adj x))
    (chain _ _ _ (convert _ _ norm) identity))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.norm_image)] (include_str "isometry.json")
  Compare.check [(`Transported.norm_image, ``norm_image)]
