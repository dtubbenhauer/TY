import TYSemigroups.LocalPivotalTests
import TYSemigroups.DiagramPivotalClosure

/-! Identify the categorical partial trace with the explicit Fourier bend. -/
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
noncomputable local instance : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance : RigidCategory C := groupIdealAdditiveRigid χ H

/-- Place a positive one-red coupon in the singleton summand of the reduced
additive category. The only change of boundary is the representative cast. -/
noncomputable def redEndCoupon (f : Diagram.Hom D red red) : B none ⟶ B none :=
  (Mat_.embedding (Object D)).map (X := strandObject J χ none) (Y := strandObject J χ none)
    (castQ (rep_strand (none : Option A)).symm (rep_strand (none : Option A)).symm f)

omit hn in
private theorem redEnd_scalar (c : k) :
    redEndCoupon χ (c • ofRaw D (.id red)) = c • 𝟙 (B none) := by
  unfold redEndCoupon
  rw [map_smul]
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  change c • castQ _ _ (ofRaw D (.id red)) = c • (𝟙 (B none)) _ _
  rw [Mat_.id_apply_self]
  congr 1

variable (j : LocalPivotalStructure χ (τ := τ) hn.out)
local notation "ρ" => localPivotalEquiv χ H j

/-- The categorical partial trace is the actual cup, cap, and endpoint
contractions used in the two Fourier overlaps. -/
theorem pivotalPartial_eq_bend (a : A) :
    rightPartial (j.val.app (B none))
      (simpleFusionP J χ none none (redChannels a) ≫ simpleFusionI J χ none none (redChannels a)) =
    redEndCoupon χ (PivotalClosure.partialPair J χ ((ρ).val : k) (binaryProjector D a)) := by
  rw [pivotalPartial_channel, PivotalClosure.partialPair_binaryProjector J χ H _
      (Pivotal.val_sq ρ), redEnd_scalar]
  rfl

end TYSemigroups.Diagram.ErasedWord
