import TYSemigroups.VertexGauge

/-! # The two contractions invariant under change of vertex bases (Lemma 4E.9)

In the mixed triple the same left and right absorption vertices appear on the
two sides. In the three-red unit overlap the channel vertex occurs on both
sides, and the two unit absorption vertices keep their prescribed bases.
The equalities are in the categorical endomorphism space of the output.
-/

namespace TYSemigroups.VertexGauge

open CategoryTheory CategoryTheory.MonoidalCategory

variable {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The `amb` coefficient is invariant. Here `ℓ` and `r` independently rescale
the left and right absorption projections. -/
theorem mixed_contraction_invariant {a m b : C}
    (irm : m ⟶ m ⊗ b) (ilm : m ⟶ a ⊗ m)
    (prm : m ⊗ b ⟶ m) (plm : a ⊗ m ⟶ m) (ℓ r : kˣ) :
    contraction ((r : k)⁻¹ • irm) ((ℓ : k)⁻¹ • ilm) ((r : k) • prm) ((ℓ : k) • plm) =
      contraction irm ilm prm plm := by
  simpa [mul_comm] using contraction_rescale irm ilm prm plm ℓ r r ℓ

/-- The `(1,1)` entry of the three-red matrix is unchanged when the unit
absorption vertices are fixed and the red-square unit-channel vertex is rescaled. -/
theorem unit_overlap_invariant {m : C}
    (il : m ⟶ (𝟙_ C) ⊗ m) (i : (𝟙_ C) ⟶ m ⊗ m)
    (p : m ⊗ m ⟶ (𝟙_ C)) (pr : m ⊗ (𝟙_ C) ⟶ m) (z : kˣ) :
    contraction il ((z : k)⁻¹ • i) ((z : k) • p) pr = contraction il i p pr := by
  simpa using contraction_rescale il i p pr z (1 : kˣ) z (1 : kˣ)

end TYSemigroups.VertexGauge
