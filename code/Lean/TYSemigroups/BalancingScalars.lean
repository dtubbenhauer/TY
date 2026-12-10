import TYSemigroups.BraidingCounts
import TYSemigroups.PivotalComplexDimension

/-! The scalar form of (8D.1) on a fusion channel. It is solved over the
field of the given braiding, using the local group identity even when the
ambient semigroup has no identity. -/

namespace TYSemigroups.Diagram.Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (p : χ.BraidingParameters τ)

/-- Naturality at a fusion vertex equates its output twist with the two
input twists followed by the positive crossing in each direction. -/
def BalancingRows (w : Option S → kˣ) : Prop :=
  ∀ (x y : Option S) (t : outputs I x y),
    w t.val = w x * w y * (normalCoefficients I χ p).value I x y t.val *
      (normalCoefficients I χ p).value I y x t.val

/-- The four rows of (8D.1) force the stated weight on every black label,
including an ambient label outside the ideal. -/
theorem BalancingRows.black {w : Option S → kˣ} (h : BalancingRows I χ p w)
    (ha : ∀ a : A, a*a=1) (s : S) :
    w (some s) = χ.pairing (I.retraction s) (I.retraction s) := by
  let a := I.retraction s
  have hm := h (some s) none ⟨none, by simp [outputs,FusionRules.simple]⟩
  change w none = w (some s) * w none * p.q a * p.q a at hm
  have hd : w (some s) * (p.q a)^2 = 1 := by
    apply mul_left_cancel (a := w none)
    calc w none * (w (some s) * (p.q a)^2)
          = w (some s) * w none * p.q a * p.q a := by rw [pow_two]; ac_rfl
      _ = w none * 1 := by rw [← hm, mul_one]
  rw [p.toRefinement.q_sq ha] at hd
  exact (eq_inv_of_mul_eq_one_left hd).trans (TYBicharacter.pairing_self_inverse ha a a)

/-- The identity channel of the red pair forces the square-one sign. -/
theorem BalancingRows.red_sign {w : Option S → kˣ} (h : BalancingRows I χ p w)
    (ha : ∀ a : A, a*a=1) : (w none * p.β)^2 = 1 := by
  have hm := h none none ⟨some (I.incl 1), by simp [outputs,FusionRules.simple]⟩
  change w (some (I.incl 1)) =
    w none * w none * (p.β / p.q (I.retraction (I.incl 1))) *
      (p.β / p.q (I.retraction (I.incl 1))) at hm
  rw [h.black I χ p ha, I.retraction_incl, map_one,
    p.toRefinement.q_one, div_one] at hm
  calc (w none * p.β)^2 = w none * w none * p.β * p.β := by rw [pow_two]; ac_rfl
    _ = 1 := hm.symm

/-- Simple twist weights of the balancing belonging to the pivotal sign. -/
noncomputable def balanceWeight (ρ : Pivotal.Sign k) : Option S → kˣ
  | none => ρ.val / p.β
  | some s => χ.pairing (I.retraction s) (I.retraction s)

@[simp] theorem balanceWeight_red (ρ : Pivotal.Sign k) :
    balanceWeight I χ p ρ none = ρ.val / p.β := rfl

@[simp] theorem balanceWeight_black (ρ : Pivotal.Sign k) (s : S) :
    balanceWeight I χ p ρ (some s) = χ.pairing (I.retraction s) (I.retraction s) := rfl

omit [Fintype A] in
private theorem pair_twice (ha : ∀ a : A, a*a=1) (a b : A) :
    χ.pairing a b * χ.pairing a b = 1 := by
  rw [← MonoidHom.mul_apply, ← map_mul, ha, map_one, MonoidHom.one_apply]

private theorem mixed_balance (ha : ∀ a : A, a*a=1) (a : A) (r : kˣ) :
    r = r * χ.pairing a a * p.q a * p.q a := by
  calc r = r * (χ.pairing a a * (p.q a)^2) := by
            rw [p.toRefinement.q_sq ha,pair_twice χ ha, mul_one]
    _ = _ := by rw [pow_two]; ac_rfl

private theorem red_balance (ha : ∀ a : A, a*a=1) (ρ : Pivotal.Sign k) (a : A) :
    χ.pairing a a = (ρ.val / p.β) * (ρ.val / p.β) * (p.β / p.q a) * (p.β / p.q a) := by
  calc χ.pairing a a = ((p.q a)^2)⁻¹ := by
            rw [p.toRefinement.q_sq ha, TYBicharacter.pairing_self_inverse ha]
    _ = (ρ.val / p.q a)^2 := by rw [div_pow, ρ.property, one_div]
    _ = ((ρ.val / p.β) * (p.β / p.q a))^2 := by
            rw [div_mul_div_cancel]
    _ = _ := by rw [pow_two]; ac_rfl

/-- Check balancing in both orders of the mixed tensor product and on
each channel of the red pair. -/
theorem balanceWeight_rows (ha : ∀ a : A, a*a=1) (ρ : Pivotal.Sign k) :
    BalancingRows I χ p (balanceWeight I χ p ρ) := by
  rintro x y ⟨t,ht⟩
  cases x with
  | none =>
    cases y with
    | none =>
      obtain ⟨a,rfl⟩ : ∃ a : A, some (I.incl a) = t := by simpa [outputs,FusionRules.simple] using ht
      simpa [balanceWeight,normalCoefficients,Coefficients.value,I.retraction_incl]
        using red_balance χ p ha ρ a
    | some s =>
      obtain rfl : t = none := by simpa [outputs,FusionRules.simple] using ht
      exact mixed_balance χ p ha (I.retraction s) _
  | some s =>
    cases y with
    | none =>
      obtain rfl : t = none := by simpa [outputs,FusionRules.simple] using ht
      simpa only [balanceWeight,normalCoefficients,Coefficients.value,mul_comm (ρ.val / p.β)]
        using mixed_balance χ p ha (I.retraction s) (ρ.val / p.β)
    | some u =>
      obtain rfl : t = some (s*u) := by simpa [outputs,FusionRules.simple] using ht
      change χ.pairing (I.retraction (s*u)) (I.retraction (s*u)) = _
      simp only [balanceWeight,normalCoefficients,Coefficients.value,map_mul,MonoidHom.mul_apply]
      ac_rfl

/-- Proposition 8D.2 on all fusion channels. The sign is read directly
from the red twist and its fixed positive identity-channel crossing. -/
noncomputable def balancingRowsEquiv (ha : ∀ a : A, a*a=1) :
    {w : Option S → kˣ // BalancingRows I χ p w} ≃ Pivotal.Sign k where
  toFun w := ⟨w.val none * p.β, w.property.red_sign I χ p ha⟩
  invFun ρ := ⟨balanceWeight I χ p ρ, balanceWeight_rows I χ p ha ρ⟩
  left_inv w := by
    apply Subtype.ext
    funext t
    cases t with
    | none => exact mul_div_cancel_right _ _
    | some s => exact (w.property.black I χ p ha s).symm
  right_inv ρ := Subtype.ext (div_mul_cancel _ _)

@[simp] theorem balancingRowsEquiv_apply (ha : ∀ a : A, a*a=1)
    (w : {w : Option S → kˣ // BalancingRows I χ p w}) :
    (balancingRowsEquiv I χ p ha w).val = w.val none * p.β := rfl

@[simp] theorem balancingRowsEquiv_symm_apply (ha : ∀ a : A, a*a=1) (ρ : Pivotal.Sign k) :
    ((balancingRowsEquiv I χ p ha).symm ρ).val = balanceWeight I χ p ρ := rfl

@[simp] theorem balanceWeight_ideal_unit (ρ : Pivotal.Sign k) :
    balanceWeight I χ p ρ (some (I.incl 1)) = 1 := by simp [I.retraction_incl]

/-- The global unit, when it exists, also has twist one. -/
@[simp] theorem balanceWeight_global_unit {M : Type*} [Monoid M] (J : GroupIdeal A M)
    (ρ : Pivotal.Sign k) : balanceWeight J χ p ρ (some 1) = 1 := by simp [J.retraction_one]

theorem card_balancingRows (ha : ∀ a : A, a*a=1) :
    Nat.card {w : Option S → kˣ // BalancingRows I χ p w} = if ringChar k = 2 then 1 else 2 :=
  (Nat.card_congr (balancingRowsEquiv I χ p ha)).trans (Pivotal.card_sign k)

/-- A fixed braiding on a nontrivial ideal has two choices over its field
of definition. In characteristic two nondegeneracy forces a single ideal label. -/
theorem card_balancingRows_nontrivial (ha : ∀ a : A, a*a=1) (hN : 1 < Fintype.card A) :
    Nat.card {w : Option S → kˣ // BalancingRows I χ p w} = 2 := by
  have hchar : ringChar k ≠ 2 := by
    intro h
    letI : Subsingleton A := ⟨fun a b => (χ.trivial_of_char_two ha h a).trans
      (χ.trivial_of_char_two ha h b).symm⟩
    letI : Unique A := uniqueOfSubsingleton 1
    simp [Fintype.card_unique] at hN
  rw [card_balancingRows I χ p ha, if_neg hchar]

/-- Characteristic two has a single balancing, including the one-channel
case; all black weights and the pivotal sign are one. -/
theorem balancingRows_char_two (ha : ∀ a : A, a*a=1) (hc : ringChar k = 2) :
    (∀ a : A, a=1) ∧ Nat.card {w : Option S → kˣ // BalancingRows I χ p w} = 1 :=
  ⟨χ.trivial_of_char_two ha hc, by rw [card_balancingRows I χ p ha, if_pos hc]⟩

private theorem field_sq_one_char_two (hc : ringChar k = 2) (u : k) (h : u^2=1) : u=1 := by
  rcases mul_self_eq_one_iff.mp (show u*u=1 by simpa only [pow_two] using h) with e | e
  · exact e
  · exact e.trans (neg_one_eq_one_iff.mpr hc)

/-- In characteristic two, normalization forces τ=β=1 on the single
red–red channel. Every simple component of a balancing is the identity. -/
theorem BalancingRows.all_one_of_char_two {w : Option S → kˣ} (h : BalancingRows I χ p w)
    (ha : ∀ a : A, a*a=1) (hc : ringChar k = 2) (H : (Fintype.card A : k)*τ^2=1) :
    τ=1 ∧ p.β=1 ∧ ∀ t, w t=1 := by
  have trivial := χ.trivial_of_char_two ha hc
  letI : Subsingleton A := ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  letI : Unique A := uniqueOfSubsingleton 1
  have ht : τ=1 := field_sq_one_char_two hc τ (by simpa [Fintype.card_unique] using H)
  have hG : p.toRefinement.gauss = 1 := by
    rw [TYBicharacter.Refinement.gauss, Fintype.sum_subsingleton _ 1, p.toRefinement.q_one, Units.val_one]
  have hb : p.β=1 := Units.ext (field_sq_one_char_two hc (p.β : k) (by simpa [ht,hG] using p.beta_sq))
  refine ⟨ht,hb,fun t => ?_⟩
  cases t with
  | none =>
    apply Units.ext
    apply field_sq_one_char_two hc
    have hsq : (w none)^2=1 := by simpa [hb] using h.red_sign I χ p ha
    exact (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hsq)
  | some s => rw [h.black I χ p ha, trivial (I.retraction s), map_one]

/-- In the complex case, positivity of the red pivotal dimension picks out
the red twist in (8D.3), for either normalization of τ. -/
theorem complex_balance_positive_iff (ψ : TYBicharacter A ℂ) {t : ℂ}
    (Q : ψ.BraidingParameters t) (H : (Fintype.card A : ℂ) * t^2=1) (ρ : Pivotal.Sign ℂ) :
    (0 < (Pivotal.redDimension ρ t).re ∧ (Pivotal.redDimension ρ t).im = 0) ↔
      balanceWeight I ψ Q ρ none = (Pivotal.positiveSign H).val / Q.β := by
  rw [Pivotal.redDimension_positive_iff H, balanceWeight_red, div_left_inj]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end TYSemigroups.Diagram.Braiding
