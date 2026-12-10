import TYSemigroups.FourStrandPairTrees

/-! # Recovering the four-strand pair units from projectors (§6E) -/
open CategoryTheory
namespace TYSemigroups.Diagram.FourStrandBlock
open RedPath RedBlocks RedSites
open scoped Classical
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "E" => evenEquiv I χ τ H 1

include H in
/-- The diagonal root projection is the sum over its complementary binary channels. -/
theorem rootProjector_pair_sum (t : A) :
    rootProjector D χ 1 t = ∑ a, e D 2 0 a * e D 2 2 (a⁻¹*t) := by
  apply (E).injective
  rw [evenEquiv_rootProjector, map_sum]
  simp only [map_mul]
  funext s
  ext x y
  simp only [Finset.sum_apply, Pi.mul_apply, Matrix.sum_apply, first I χ H, last I χ H,
    Matrix.diagonal_mul]
  rw [Finset.sum_eq_single (x 0)]
  · by_cases hs : s = t
    · subst s
      simp [Matrix.diagonal_apply, Matrix.one_apply, Pi.single_eq_same]
    · have ne : x 0 ≠ s * ((x 0)⁻¹*t)⁻¹ := by
        intro he
        apply hs
        calc s = (s * ((x 0)⁻¹*t)⁻¹) * ((x 0)⁻¹*t) := by rw [mul_assoc, inv_mul_cancel, mul_one]
             _ = t := by rw [← he]; simp
      by_cases h : x = y
      · subst y
        simp only [mul_inv_rev, inv_inv] at ne
        simp [Pi.single_eq_of_ne hs, Matrix.diagonal_apply, ne]
      · simp [Pi.single_eq_of_ne hs, Matrix.diagonal_apply, h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

include H in
/-- A pair matrix unit is a word in binary projectors. Both end projectors
in this word are on the first site. -/
theorem pairUnit_from_projectors (t a d : A) :
    (Fintype.card A : k) • (rootProjector D χ 1 t * e D 2 0 a * e D 2 1 1 * e D 2 0 d) =
      pairUnit I χ t a d := by
  have swap : rootProjector D χ 1 t * e D 2 0 a * e D 2 1 1 * e D 2 0 d =
      rootProjector D χ 1 t * e D 2 0 a * e D 2 1 1 * e D 2 2 (d⁻¹*t) := by
    apply (E).injective
    simp only [map_mul, evenEquiv_rootProjector]
    funext s
    simp only [Pi.mul_apply]
    by_cases h : s = t
    · subst s
      rw [first I χ H t d, last I χ H]
      simp [mul_comm, mul_assoc, mul_left_comm]
    · simp [Pi.single_eq_of_ne h]
  rw [swap, sandwich_pair_trees I χ H, smul_smul]
  have hn : (Fintype.card A : k) ≠ 0 := by intro he; simp [he] at H
  rw [χ.value_symm _ 1, χ.value_one_left]
  simp [hn, mul_comm, mul_left_comm, mul_assoc]

end
end TYSemigroups.Diagram.FourStrandBlock
