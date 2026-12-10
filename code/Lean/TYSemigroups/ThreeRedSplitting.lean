import TYSemigroups.ThreeRedDiagrams

/-!
# The splitting form of the three-red recoupling

Each splitting is expanded by inserting the identity as the sum of the
opposite pair-projectors. The coefficients are the two overlaps in (6A.7).
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ

theorem change_left_splitting (hτ : (Fintype.card A : k) * τ^2 = 1) (a : A) :
    IL D a = ∑ b, χ.fourier τ b a • IR D b := by
  classical
  calc
    IL D a = compQ D (IL D a) (ofRaw D (Raw.id triple)) := (compQ_id_right D _).symm
    _ = compQ D (IL D a) (∑ b, compQ D (PR D b) (IR D b)) :=
      congrArg (compQ D (IL D a)) (completeR D).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [← compQ_assoc D (IL D a) (PR D b), overlap_left_right I χ hτ]
      simp only [map_smul, LinearMap.smul_apply, compQ_id_left]

variable (τ)

theorem change_right_splitting (b : A) :
    IR D b = ∑ a, χ.inverseFourier τ a b • IL D a := by
  classical
  calc
    IR D b = compQ D (IR D b) (ofRaw D (Raw.id triple)) := (compQ_id_right D _).symm
    _ = compQ D (IR D b) (∑ a, compQ D (PL D a) (IL D a)) :=
      congrArg (compQ D (IR D b)) (completeL D).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← compQ_assoc D (IR D b) (PL D a), overlap_right_left I χ]
      simp only [map_smul, LinearMap.smul_apply, compQ_id_left]

end TYSemigroups.Diagram.ThreeRedTrees
