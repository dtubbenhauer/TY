import TYSemigroups.BraidingGauss

/-! The Gaussian Fourier kernel of Proposition 8C.1, over the ground field
of the normalized TY datum. -/
namespace TYSemigroups.TYBicharacter

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)

/-- The inverse refinement has the same polar form since its values on
pairs are self-inverse in a braided datum. -/
private def inverseRefinement (Q : χ.Refinement) (h : ∀ a : A, a*a=1) : χ.Refinement where
  q a := (Q.q a)⁻¹
  twist a b := by
    rw [Q.twist, mul_inv_rev, mul_inv_rev, TYBicharacter.pairing_self_inverse h]
    ac_rfl

include H in
/-- The scale for the inverse Gauss sum, over the field of definition. -/
private theorem inverse_gauss_scale (P : χ.BraidingParameters τ) (h : ∀ a : A, a*a=1) :
    τ^2 * (P.β : k) * (inverseRefinement χ P.toRefinement h).gauss = τ / P.β := by
  apply (eq_div_iff P.β.ne_zero).mpr
  have hprod := P.toRefinement.gauss_product
  change (∑ b : A, (P.q b : k)⁻¹) * P.toRefinement.gauss = _ at hprod
  have hG : (inverseRefinement χ P.toRefinement h).gauss = ∑ b : A, (P.q b : k)⁻¹ := by
    simp only [Refinement.gauss, inverseRefinement, Units.val_inv_eq_inv_val]
  rw [hG]
  calc
    _ = τ^2 * (P.β : k)^2 * (∑ b : A, (P.q b : k)⁻¹) := by ring
    _ = τ * ((Fintype.card A : k) * τ^2) := by rw [P.beta_sq, ← hprod]; ring
    _ = τ := by rw [H, mul_one]

variable [DecidableEq A]

include H in
/-- The inverse Fourier transform of the diagonal red crossing has a
quadratic-refinement kernel in target row a and source column b. -/
theorem conjugated_crossing_entry (P : χ.BraidingParameters τ) (ha : ∀ a : A, a*a=1)
    (a b : A) :
    (χ.inverseFourier τ * Matrix.diagonal (fun d => (P.β : k) / (P.q d : k)) *
      χ.fourier τ) a b = (τ / (P.β : k)) * (P.q (a*b) : k) := by
  let Q := inverseRefinement χ P.toRefinement ha
  have shift : (∑ d : A, (P.q d : k)⁻¹ * χ.value (a*b) d) =
      Q.gauss * (P.q (a*b) : k) := by
    simpa only [Q, inverseRefinement, Units.val_inv_eq_inv_val, div_eq_mul_inv, inv_inv]
      using Q.gauss_shift (a*b)
  calc
    _ = τ^2 * (P.β : k) * ∑ d : A, (P.q d : k)⁻¹ * χ.value (a*b) d := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Matrix.mul_diagonal, χ.fourier_apply, TYBicharacter.value_self_inverse ha,
        TYBicharacter.inverseFourier, χ.value_mul_left]
      ring
    _ = _ := by rw [shift, ← mul_assoc, inverse_gauss_scale χ H P ha]

omit [Fintype A] [DecidableEq A] in
theorem inverseFourier_eq_fourier (ha : ∀ a : A, a*a=1) :
    χ.inverseFourier τ = χ.fourier τ := by
  ext a b
  change τ * χ.value a b = χ.fourier τ a b
  rw [χ.fourier_apply, TYBicharacter.value_self_inverse ha, χ.value_symm b a]

end TYSemigroups.TYBicharacter
