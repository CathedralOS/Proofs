import Receive
import Compare

namespace Inequality.Adic.Hecke.Reference

theorem recover_norm (X : Type u) (mul : X → X → X) (inv : X → X) (one : X)
    (same : X → X → Prop) (nz : X → Prop)
    (chain : ∀ a b c, same a b → same b c → same a c)
    (left : ∀ a b c, same b c → same (mul a b) (mul a c))
    (right : ∀ a b c, same a b → same (mul a c) (mul b c))
    (group : ∀ a b c, same (mul a (mul b c)) (mul (mul a b) c))
    (rotate : ∀ a b c, same (mul (mul a b) c) (mul (mul c a) b))
    (inverse : ∀ a, nz a → same (mul (inv a) a) one)
    (unit : ∀ a, same (mul one a) a)
    (p n s : X) (hp : nz p) (hs : nz s) :
    same (mul (mul p n) (mul (inv s) (mul s (inv p)))) n :=
  chain _ _ _ (left _ _ _ (chain _ _ _ (group _ _ _)
    (chain _ _ _ (right _ _ _ (inverse s hs)) (unit _))))
    (chain _ _ _ (rotate _ _ _) (chain _ _ _ (right _ _ _ (inverse p hp)) (unit _)))

end Inequality.Adic.Hecke.Reference

open Lean Inequality.Adic.Hecke.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.recover_norm)] (include_str "proof.json")
  Compare.check [(`Transported.recover_norm, ``recover_norm)]
