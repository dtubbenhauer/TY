import TYSemigroups.RedDiagramGeneration

/-! The first two equalities of Lemma 6B.3. Columns are splitting paths
in prefix order. On an odd paper site the projector selects a difference.
On an even site it replaces one prefix with a Fourier-weighted sum. -/

namespace TYSemigroups.Diagram.RedSites
open RedBlocks RedClock

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ

/-- Every matrix coefficient of the placed pair projector on an odd red power. -/
theorem oddEquiv_e_entry (r : ℕ) (i : Fin (2*r+2)) (b : A) (row col : Path A (r+1)) :
    oddEquiv I χ τ hτ (r+1) (e D (2*r+1) i b) row col =
      projectorEntry χ 1 i b row col := by
  classical
  rw [fourier_inversion D χ hτ]
  simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, oddEquiv_u I χ hτ]
  exact operator_projection_entry χ hτ (fun _ : PUnit.{1} => (1 : A)) PUnit.unit i b row col

/-- Every matrix coefficient of the placed pair projector in an even root block. -/
theorem evenEquiv_e_entry (r : ℕ) (i : Fin (2*r+1)) (b t : A) (row col : Path A r) :
    evenEquiv I χ τ hτ r (e D (2*r) i b) t row col =
      projectorEntry χ t i b row col := by
  classical
  rw [fourier_inversion D χ hτ]
  simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, evenEquiv_u I χ hτ]
  exact operator_projection_entry χ hτ id t i b row col

end TYSemigroups.Diagram.RedSites
