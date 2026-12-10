import TYSemigroups.SimpleSplitting
import TYSemigroups.FixedTreeCoordinates

/-! The row of the simple associator is the right intermediate and its
column is the left intermediate. This fixes the sign of the three-red entry. -/

namespace TYSemigroups.Diagram
open ThreeRedTrees
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

def redLeftChannel (a : A) : LeftChannel I none none none none :=
  ⟨⟨some (I.incl a), by classical simp [outputs, FusionRules.simple]⟩,
    by classical simp [outputs, FusionRules.simple]⟩

def redRightChannel (b : A) : RightChannel I none none none none :=
  ⟨⟨some (I.incl b), by classical simp [outputs, FusionRules.simple]⟩,
    by classical simp [outputs, FusionRules.simple]⟩

/-- The actual three-red associator is the forward Fourier matrix, with
right row b and left column a. -/
theorem simpleAssociator_fourier (a b : A) :
    simpleAssociator I χ hτ none none none none (Finsupp.single (redLeftChannel I a) 1)
      (redRightChannel I b) = χ.fourier τ b a := by
  classical
  have H := simpleAssociator_overlap I χ hτ _ _ _ _ (redLeftChannel I a) (redRightChannel I b)
  rw [leftChannelTree_include] at H
  change compQ D (IL D a) (PR D b) = _ at H
  rw [overlap_left_right I χ hτ] at H
  have scalar := congrArg (rootScalar I χ τ hτ none) H
  simpa using scalar.symm

/-- Inverting the associator exchanges row and column and uses F⁻¹. -/
theorem simpleAssociator_inverseFourier (a b : A) :
    (simpleAssociator I χ hτ none none none none).symm (Finsupp.single (redRightChannel I b) 1)
      (redLeftChannel I a) = χ.inverseFourier τ a b := by
  classical
  have H := simpleAssociator_inverse_overlap I χ hτ _ _ _ _ (redLeftChannel I a) (redRightChannel I b)
  rw [rightChannelTree_include] at H
  change compQ D (IR D b) (PL D a) = _ at H
  rw [overlap_right_left I χ] at H
  exact smul_left_injective k (strand_identity_ne_zero I χ τ hτ none) H.symm

end TYSemigroups.Diagram
