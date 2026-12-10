import TYSemigroups.ThreeRedSplitting

/-! The clock and shift on the three-red splitting tree in (6B.6).
The source path has channel `a`. After a right pair projection the
coefficient of the target path `c` is the product of the two recouplings. -/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
  (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "idM" => ofRaw D (Raw.id (red (S := S)))

include hτ in
theorem IL_right_projector (b a : A) :
    compQ D (IL D a) (tensorQ D idM (binaryProjector D b)) =
      ∑ c, (χ.value (c * a⁻¹) b / (Fintype.card A : k)) • IL D c := by
  classical
  rw [← right_pair_projector, ← compQ_assoc, overlap_left_right I χ hτ]
  simp only [map_smul, LinearMap.smul_apply, compQ_id_left, change_right_splitting I χ τ,
    Finset.smul_sum, smul_smul]
  have hn : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at hτ
  have ht : τ^2 = (Fintype.card A : k)⁻¹ := (eq_inv_of_mul_eq_one_right hτ)
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [χ.fourier_apply, TYBicharacter.inverseFourier, χ.value_mul_left, χ.value_inv_left,
    div_eq_mul_inv, ← ht, pow_two]
  ac_rfl

include hτ in
/-- The right Fourier operator shifts this one coordinate by `x⁻¹`. -/
theorem IL_right_fourier (x a : A) :
    compQ D (IL D a) (tensorQ D idM (∑ b, χ.value x b • binaryProjector D b)) =
      IL D (x⁻¹ * a) := by
  classical
  simp only [map_sum, map_smul, IL_right_projector I χ hτ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← mul_div_assoc, ← χ.value_mul_left, div_eq_mul_inv, ← Finset.sum_mul,
    χ.character_sum]
  have hn : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at hτ
  have cond (c : A) : x * (c * a⁻¹) = 1 ↔ c = x⁻¹ * a := by
    rw [← mul_assoc, mul_inv_eq_one, eq_inv_mul_iff_mul_eq]
  simp [cond, ite_mul, hn, ite_smul]

theorem IL_left_projector [DecidableEq A] (b a : A) :
    compQ D (IL D a) (tensorQ D (binaryProjector D b) idM) =
      if a = b then IL D a else 0 := by
  rw [← left_pair_projector]
  change compQ D (IL D a) (compQ D (PL D b) (IL D b)) = _
  rw [← compQ_assoc, cancelL]
  split <;> simp_all

theorem IL_left_fourier (x a : A) :
    compQ D (IL D a) (tensorQ D (∑ b, χ.value x b • binaryProjector D b) idM) =
      χ.value x a • IL D a := by
  classical
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    IL_left_projector, smul_ite, smul_zero]
  simp

end TYSemigroups.Diagram.ThreeRedTrees
