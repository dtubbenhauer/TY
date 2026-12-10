import TYSemigroups.BraidingRows


/-! Solving the two hexagons. The two mixed crossings, even outside the
group ideal, are forced by the same local refinement. -/
namespace TYSemigroups.Diagram.Braiding
open TYBicharacter
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
namespace Coefficients
variable (d : Coefficients A S k)

theorem black_forced (h : Rows I χ (τ := τ) d) (s t : S) :
    d.black s t = χ.pairing (I.retraction s) (I.retraction t) := by
  apply mul_right_cancel (b := d.left s)
  rw [← h.bbm, χ.symmetric, mul_comm]

theorem exponent_two (h : Rows I χ (τ := τ) d) (j : Rows I χ (τ := τ) d.reverse) (a : A) :
    a*a = 1 := by
  by_contra hn
  obtain ⟨b,hb⟩ := χ.nondegenerate _ hn
  have hb' := black_forced I χ d.reverse j (I.incl b) (I.incl a)
  simp only [reverse, I.retraction_incl, black_forced I χ d h, χ.symmetric b a] at hb'
  exact hb (by simp only [map_mul, MonoidHom.mul_apply]; exact (congrArg (fun z => z * χ.pairing a b) hb').symm.trans (inv_mul_cancel _))

noncomputable def refinement (h : Rows I χ (τ := τ) d) : χ.Refinement where
  q a := d.right (I.incl a)
  twist a b := by
    rw [map_mul, h.mbb, I.retraction_incl, I.retraction_incl]
    ac_rfl

theorem right_red (h : Rows I χ (τ := τ) d) (ha : ∀ a : A, a*a=1) (s : S) :
    d.right s * d.red (I.retraction s) = d.red 1 := by
  simpa [ha] using (h.mbm s (I.retraction s)).symm

theorem left_red (j : Rows I χ (τ := τ) d.reverse) (ha : ∀ a : A, a*a=1) (s : S) :
    d.left s * d.red (I.retraction s) = d.red 1 := by
  simpa [reverse, mul_comm] using congrArg Inv.inv (right_red I χ d.reverse j ha s)

variable (H : (Fintype.card A : k) * τ^2 = 1)

noncomputable def extract (h : Rows I χ (τ := τ) d) : χ.BraidingParameters τ where
  toRefinement := refinement I χ d h
  β := d.red 1
  beta_sq := by
    have E := h.mmm 1 1
    simp only [TYBicharacter.fourier_apply, TYBicharacter.value_one_left, inv_one, mul_one,
      show ∀ b : A, χ.value b 1 = 1 by intro b; simp [TYBicharacter.value]] at E
    have e : τ^2 * (refinement I χ d h).gauss = (d.red 1 : k)*τ*(d.red 1 : k) := by
      rw [← E, Refinement.gauss, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp [refinement]; ring
    have hn : τ ≠ 0 := by rintro rfl; simp at H
    apply mul_left_cancel₀ hn
    linear_combination -e

end Coefficients

/-- Formula (8B.6) on the four kinds of binary vertices. -/
noncomputable def normalCoefficients (p : χ.BraidingParameters τ) : Coefficients A S k where
  black s t := χ.pairing (I.retraction s) (I.retraction t)
  left s := p.q (I.retraction s)
  right s := p.q (I.retraction s)
  red a := p.β / p.q a

theorem normal_extract (d : Coefficients A S k) (H : (Fintype.card A : k) * τ^2=1)
    (h : d.Rows I χ (τ := τ)) (j : d.reverse.Rows I χ (τ := τ)) :
    normalCoefficients I χ (d.extract I χ H h) = d := by
  let ha := d.exponent_two I χ h j
  have ideal (a : A) : d.right (I.incl a) * d.red a = d.red 1 := by
    simpa [I.retraction_incl] using d.right_red I χ h ha (I.incl a)
  apply Coefficients.ext
  · funext s t
    exact (d.black_forced I χ h s t).symm
  · funext s
    apply mul_right_cancel (b := d.red (I.retraction s))
    exact (ideal _).trans (d.left_red I χ j ha s).symm
  · funext s
    apply mul_right_cancel (b := d.red (I.retraction s))
    exact (ideal _).trans (d.right_red I χ h ha s).symm
  · funext a
    apply div_eq_iff_eq_mul.mpr
    simpa [mul_comm] using (ideal a).symm

theorem normal_rows (p : χ.BraidingParameters τ) (ha : ∀ a : A, a*a=1)
    (H : (Fintype.card A : k) * τ^2=1) :
    (normalCoefficients I χ p).Rows I χ (τ := τ) := by
  classical
  have inv (a : A) : a⁻¹=a := inv_eq_of_mul_eq_one_right (ha a)
  constructor
  · intro _ _ _; simp [normalCoefficients]
  · intro _ _; dsimp [normalCoefficients]; rw [χ.symmetric]; ac_rfl
  · intro _ _; dsimp [normalCoefficients]; ac_rfl
  · intro _ _; simp [normalCoefficients, p.twist]; ac_rfl
  · intro s a
    simp only [normalCoefficients, I.retraction_incl, inv, map_mul]
    change χ.pairing _ _ * χ.pairing _ _ = _
    rw [← p.toRefinement.q_sq ha]
    simp [pow_two, mul_comm, mul_left_comm]
  · intro s a
    simp only [normalCoefficients, p.twist, map_mul]
    rw [← p.toRefinement.q_sq ha]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
    field_simp
    ring
  · intro s a
    rw [mul_comm a]
    simp only [normalCoefficients, p.twist, map_mul]
    rw [← p.toRefinement.q_sq ha]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
    field_simp
    ring
  · intro a c
    have hn : τ ≠ 0 := by rintro rfl; simp at H
    have eq := (p.toRefinement.fourier_hexagon_iff ha hn p.β).mpr p.beta_sq
    have e := congrFun (congrFun eq c) a
    rw [Matrix.mul_apply] at e
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    simp only [normalCoefficients, I.retraction_incl, Units.val_div_eq_div_val]
    convert e using 1
    · apply Finset.sum_congr rfl
      intro b _
      ac_rfl
    · ac_rfl

/-- The reciprocal crossings satisfy the other hexagon. Their scalar
normalization uses both Gauss sums and the TY normalization. -/
noncomputable def reciprocalParameters (p : χ.BraidingParameters τ) (ha : ∀ a : A, a*a=1)
    (H : (Fintype.card A : k) * τ^2=1) : χ.BraidingParameters τ where
  q a := (p.q a)⁻¹
  twist a b := by rw [p.twist, mul_inv_rev, mul_inv_rev, pairing_self_inverse ha]; ac_rfl
  β := p.β⁻¹
  beta_sq := by
    simp only [Refinement.gauss, Units.val_inv_eq_inv_val]
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [p.beta_sq]
    calc _ = (∑ b, (↑(p.q b) : k)⁻¹) * p.toRefinement.gauss * τ^2 := by ring
         _ = 1 := by rw [p.toRefinement.gauss_product, H]

theorem normal_reverse (p : χ.BraidingParameters τ) (ha : ∀ a : A, a*a=1)
    (H : (Fintype.card A : k) * τ^2=1) :
    (normalCoefficients I χ p).reverse = normalCoefficients I χ (reciprocalParameters χ p ha H) := by
  apply Coefficients.ext
  · funext s t; dsimp [Coefficients.reverse,normalCoefficients]; rw [pairing_self_inverse ha, χ.symmetric]
  · rfl
  · rfl
  · funext a; simp [normalCoefficients, Coefficients.reverse, reciprocalParameters, div_eq_mul_inv, mul_comm]

end TYSemigroups.Diagram.Braiding
