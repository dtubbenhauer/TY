import TYSemigroups.ExamplePivotalCyclic
import TYSemigroups.PivotalProjectorTrace

/-! The cyclic test on the classified negative pivotal structure, using the
categorical closures on finite sums of local diagrams. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Example6A9
open ThreeRedSign ErasedWord PivotalTrace ThreeRedTrees

local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J bicharacter (3 : K)
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "m" => simpleSum J bicharacter (τ := (3 : K)) none

local instance normFact : Fact ((Fintype.card C₃ : K) * (3 : K)^2 = 1) := ⟨normalization⟩
noncomputable local instance cyclicMon : MonoidalCategory C := additiveMonoidalCategory J bicharacter normalization
noncomputable local instance cyclicRigid : RigidCategory C := groupIdealAdditiveRigid bicharacter normalization

/-- The actual pivotal structure with negative sign in the cyclic example. -/
noncomputable def negativePivot : LocalPivotalStructure bicharacter normalization :=
  (localPivotalEquiv bicharacter normalization).symm (Pivotal.minusSign K)

private theorem dimension_value :
    Pivotal.redDimension (localPivotalEquiv bicharacter normalization negativePivot) (3 : K) = 4 := by
  rw [negativePivot, Equiv.apply_symm_apply]
  change (-1 : K) * (3 : K)⁻¹ = 4
  rw [inv_eq_of_mul_eq_one_right (by decide : (3 : K) * 9 = 1)]
  decide

/-- Closing the singleton red cup by its raw cap in the additive diagram category. -/
theorem categoricalRaw_nine :
    let p := singletonSumPairing J bicharacter normalization _ _
      (redStrandPairing J bicharacter normalization rfl)
    p.coevaluation' ≫ p.evaluation' = (9 : K) • 𝟙 (𝟙_ C) := by
  simpa only [inv_eq_of_mul_eq_one_right (by decide : (3 : K) * 9 = 1)] using
    (localRedPair_loop bicharacter (τ := (3 : K)))

/-- Full categorical closure of the red identity, in both orientations. -/
theorem categoricalRed_four :
    right (negativePivot.val.app m) (𝟙 m) = (4 : K) • 𝟙 (𝟙_ C) ∧
    left (negativePivot.val.app m) (𝟙 m) = (4 : K) • 𝟙 (𝟙_ C) := by
  simpa only [Option.isNone_none, if_true, dimension_value] using
    localPivotal_dimensions bicharacter normalization negativePivot none

/-- Second-strand pivotal closure on the actual two-red projectors in the
additive category. Choosing a fixes the output of the fusion vertex. -/
theorem categoricalPartial_ten (a : C₃) :
    rightPartial (negativePivot.val.app m)
      (simpleFusionP J bicharacter none none (redChannels a) ≫
       simpleFusionI J bicharacter none none (redChannels a)) = (10 : K) • 𝟙 m := by
  rw [pivotalPartial_channel, dimension_value]
  rw [inv_eq_of_mul_eq_one_right (by decide : (4 : K) * 10 = 1)]

/-- The same partial trace on the separately defined positive diagram
projector, included and conjugated by the binary-boundary comparison. -/
theorem categoricalProjector_ten (a : C₃) :
    rightPartial (negativePivot.val.app m)
      ((binaryCouponIso bicharacter).hom ≫ (includeCoupon bicharacter).map
        (binaryProjector D a : pos D pair ⟶ pos D pair) ≫ (binaryCouponIso bicharacter).inv) =
      (10 : K) • 𝟙 m := by
  rw [pivotalPartial_binaryProjector, dimension_value]
  rw [inv_eq_of_mul_eq_one_right (by decide : (4 : K) * 10 = 1)]

end TYSemigroups.Diagram.Example6A9
