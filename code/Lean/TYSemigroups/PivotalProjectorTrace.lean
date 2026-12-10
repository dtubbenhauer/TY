import TYSemigroups.LocalPivotalTests
import TYSemigroups.SingletonChannelProjector

/-! Lemma 7F.1 applied to the positive diagram coupon in the actual
local additive category, using the explicit two-strand boundary comparison. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open ThreeRedTrees PivotalTrace

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum J χ (τ := τ)
local notation "F" => includeCoupon χ (τ := τ)
noncomputable local instance projectorTraceMonoidal : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance projectorTraceRigid : RigidCategory C := groupIdealAdditiveRigid χ H

/-- Closing the right output and input of the named binary idempotent in
the additive category using any of the classified pivotal structures. -/
theorem pivotalPartial_binaryProjector (j : LocalPivotalStructure χ H) (a : A) :
    let e := binaryCouponIso χ (τ := τ)
    rightPartial (j.val.app (B none)) (e.hom ≫ (F).map
      (binaryProjector D a : pos D pair ⟶ pos D pair) ≫ e.inv) =
      (Pivotal.redDimension (localPivotalEquiv χ H j) τ)⁻¹ • 𝟙 (B none) := by
  dsimp only
  rw [binaryCouponIso_conjugate]
  exact pivotalPartial_channel χ j (redChannels a)

end TYSemigroups.Diagram.ErasedWord
