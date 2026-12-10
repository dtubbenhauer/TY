import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic

/-!
# Changing the chosen vertex maps

In (4A.4) the channel on the left is a splitting, and the channel on the
right a projection. Rescaling the four individual vertex maps in this actual
categorical composite gives the ratio in (4A.8).
-/

namespace TYSemigroups.VertexGauge

open CategoryTheory CategoryTheory.MonoidalCategory

variable {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {r s t u e f : C}

/-- The contraction `Pʳ_f α Iˡ_e` in (4A.4), with its two inclusions and
two projections written out in the order of composition. -/
def contraction (iet : u ⟶ e ⊗ t) (irs : e ⟶ r ⊗ s)
    (pst : s ⊗ t ⟶ f) (prf : r ⊗ f ⟶ u) : u ⟶ u :=
  iet ≫ (irs ▷ t) ≫ (α_ r s t).hom ≫ (r ◁ pst) ≫ prf

/-- The two output vertex scalars multiply the contraction, and the two
input vertex scalars divide it. -/
theorem contraction_rescale (iet : u ⟶ e ⊗ t) (irs : e ⟶ r ⊗ s)
    (pst : s ⊗ t ⟶ f) (prf : r ⊗ f ⟶ u) (zrs zet zst zrf : kˣ) :
    contraction ((zet : k)⁻¹ • iet) ((zrs : k)⁻¹ • irs)
      ((zst : k) • pst) ((zrf : k) • prf) =
      ((zst : k) * zrf / ((zrs : k) * zet)) • contraction iet irs pst prf := by
  simp only [contraction, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, div_eq_mul_inv, mul_inv_rev]
  congr 1
  ac_rfl

/-- Lemma 4A.7. If the coefficients are read by contracting against the
identity of the nonzero root `u`, their values transform by (4A.8). -/
theorem coefficient_rescale (iet : u ⟶ e ⊗ t) (irs : e ⟶ r ⊗ s)
    (pst : s ⊗ t ⟶ f) (prf : r ⊗ f ⟶ u) (zrs zet zst zrf : kˣ)
    (F F' : k) (hu : 𝟙 u ≠ 0)
    (hF : contraction iet irs pst prf = F • 𝟙 u)
    (hF' : contraction ((zet : k)⁻¹ • iet) ((zrs : k)⁻¹ • irs)
      ((zst : k) • pst) ((zrf : k) • prf) = F' • 𝟙 u) :
    F' = (zst : k) * zrf / ((zrs : k) * zet) * F := by
  apply smul_left_injective k hu
  dsimp only
  rw [← hF', contraction_rescale, hF, smul_smul]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Rescaling a split pair preserves its composite, so both the diagonal
relations and the summands in the resolution of the identity are unchanged. -/
theorem scaled_pair {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (z : kˣ) :
    ((z : k)⁻¹ • i) ≫ ((z : k) • p) = i ≫ p ∧
      ((z : k) • i) ≫ ((z : k)⁻¹ • p) = i ≫ p := by
  simp [smul_smul]

/-- An off-diagonal zero composite stays zero under independent scalings. -/
theorem scaled_orthogonal {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z)
    (hip : i ≫ p = 0) (z₁ z₂ : kˣ) : ((z₁ : k)⁻¹ • i) ≫ ((z₂ : k) • p) = 0 := by
  simp [hip]

end TYSemigroups.VertexGauge
