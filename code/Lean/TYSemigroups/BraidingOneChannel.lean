import TYSemigroups.BraidingClassification
import TYSemigroups.PivotalSigns

/-! With just the local identity as a channel, the parameter is a square
root of τ in the given field. -/
namespace TYSemigroups.TYBicharacter
variable {A k : Type*} [CommGroup A] [Field k] [Fintype A] [Subsingleton A]
    (χ : TYBicharacter A k) (τ : k)

theorem Refinement.gauss_singleton (q : χ.Refinement) : q.gauss = 1 := by
  rw [Refinement.gauss, Fintype.sum_subsingleton _ (1 : A), q.q_one, Units.val_one]

/-- The two choices, when distinct and defined over k, are the two square
roots of τ. There is no independent choice of a refinement. -/
def singletonParametersEquiv :
    χ.BraidingParameters τ ≃ {β : kˣ // (β : k)^2 = τ} where
  toFun p := ⟨p.β,by simpa [p.toRefinement.gauss_singleton] using p.beta_sq⟩
  invFun z := {
    q := fun _ => 1
    twist := fun a b => by rw [Subsingleton.elim a 1]; simp
    β := z.1
    beta_sq := by rw [Refinement.gauss_singleton, mul_one]; exact z.2 }
  left_inv p := by
    apply BraidingParameters.ext
    · funext a
      rw [Subsingleton.elim a 1]
      exact p.toRefinement.q_one.symm
    · rfl
  right_inv z := Subtype.ext rfl

/-- Every field of characteristic two has a unique parameter for a normalized
one-channel datum: both τ and β equal one. -/
theorem singleton_char_two (h : ringChar k = 2) (H : (Fintype.card A : k) * τ^2=1) :
    τ = 1 ∧ Nat.card (χ.BraidingParameters τ) = 1 := by
  letI : Unique A := uniqueOfSubsingleton 1
  have root {a : k} (e : a^2 = 1) : a = 1 :=
    (mul_self_eq_one_iff.mp (by simpa [sq] using e)).elim id (·.trans (neg_one_eq_one_iff.mpr h))
  have ht : τ = 1 := root (by simpa [Fintype.card_unique] using H)
  refine ⟨ht,?_⟩
  subst τ
  rw [Nat.card_congr (singletonParametersEquiv χ 1)]
  letI : Nonempty {z : kˣ // (z : k)^2 = 1} := ⟨⟨1,by simp⟩⟩
  letI : Subsingleton {z : kˣ // (z : k)^2 = 1} :=
    ⟨fun x y => Subtype.ext (Units.ext ((root x.2).trans (root y.2).symm))⟩
  exact Nat.card_unique

end TYSemigroups.TYBicharacter
