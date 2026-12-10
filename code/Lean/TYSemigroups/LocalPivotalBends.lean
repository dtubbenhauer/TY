import TYSemigroups.PivotalBends
import TYSemigroups.LocalPivotalClassification

/-! The flags on simple cups and caps are the chosen pivotal maps in the
coordinates of the actual strand pairings. A full turn on an arbitrary coupon
in the additive local category is the double mate. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.PivotalBends

section
variable {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} [HasRightDual X] [HasRightDual (Xᘁ)]

/-- Express the opposite pivotal pairing on a specified dual strand using
the unique isomorphism with the chosen right dual. -/
def inStrandCoordinates (p : ExactPairing X Y) (j : X ≅ (Xᘁ)ᘁ) : ExactPairing Y X :=
  @exactPairingCongrLeft C _ _ Y (Xᘁ) X (oppositeChosen j)
    (rightDualIso p (HasRightDual.exact (X := X)))

private theorem cup_comparison {S U V : C} (p : ExactPairing S U) (q : ExactPairing S V) :
    p.coevaluation' ≫ S ◁ (rightDualIso p q).hom = q.coevaluation' := by
  simpa using @coevaluation_comp_rightAdjointMate C _ _ S S
    {rightDual := V, exact := q} {rightDual := U, exact := p} (𝟙 S)

private theorem cap_comparison {S U V : C} (p : ExactPairing S U) (q : ExactPairing S V) :
    (rightDualIso p q).hom ▷ S ≫ q.evaluation' = p.evaluation' := by
  simpa using @rightAdjointMate_comp_evaluation C _ _ S S
    {rightDual := V, exact := q} {rightDual := U, exact := p} (𝟙 S)

private theorem pairing_ext {S T : C} (p q : ExactPairing S T)
    (h : p.coevaluation' = q.coevaluation') (g : p.evaluation' = q.evaluation') : p = q := by
  cases p
  cases q
  congr

variable {k : Type*} [Field k] [Preadditive C] [CategoryTheory.Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In strand coordinates, inserting the pivotal isomorphism on the cap
and its inverse on the cup multiplies them by reciprocal scalars. -/
theorem scaled_opposite (p : ExactPairing X Y) (q : ExactPairing Y X) (z : kˣ) :
    inStrandCoordinates p (PivotalTrace.scaledIso z (PivotalTrace.pairBidual p q)) =
      flagPairing q z := by
  let u := rightDualIso p (HasRightDual.exact (X := X))
  let w := @exactPairingCongrLeft C _ _ (Xᘁ) Y X q u.symm
  let hY := HasRightDual.exact (X := Xᘁ)
  let v := rightDualIso w hY
  apply pairing_ext
  · change (hY.coevaluation' ≫ (Xᘁ) ◁ ((↑z⁻¹ : k) • v.inv)) ≫ u.inv ▷ X =
      (↑z⁻¹ : k) • q.coevaluation'
    rw [← cup_comparison w hY]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
    congr 1
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      (show (rightDualIso w hY).hom ≫ v.inv = 𝟙 _ from v.hom_inv_id),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    change (q.coevaluation' ≫ u.hom ▷ X) ≫ u.inv ▷ X = _
    simp
  · change X ◁ u.hom ≫ ((z : k) • v.hom) ▷ (Xᘁ) ≫ hY.evaluation' = (z : k) • q.evaluation'
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, cap_comparison w hY]
    congr 1
    change X ◁ u.hom ≫ X ◁ u.inv ≫ q.evaluation' = _
    simp

end
end TYSemigroups.Diagram.PivotalBends

namespace TYSemigroups.Diagram.ErasedWord
open PivotalBends
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)
noncomputable local instance localBendsMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance localBendsRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance localBendsAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance localBendsLinear : MonoidalLinear k C := additiveMonoidalLinear J χ H

variable (j : LocalPivotalStructure χ (τ := τ) hn.out)

local notation "M" t => singletonMutual J χ (DualChannels.erasedMutual χ H t)

/-- The opposite pairing for an arbitrary pivot, read on the specified
inverse-labelled or red strand, has exactly the flags in Lemma 7E.1. -/
theorem pivotalOpposite_onStrand (t : Option A) :
    inStrandCoordinates (M t).p (j.val.app (B t)) = flagPairing (M t).q
      (PivotalCharacters.colour (localPivotalEquiv χ H j).val t) := by
  rw [localPivotalEquiv_app]
  have h : strandBidual χ H t = PivotalTrace.pairBidual (M t).p (M t).q := by
    cases t <;> rfl
  rw [h, scaled_opposite]

/-- The four oriented snakes straighten on every object with the chosen pivot. -/
theorem pivotal_four_snakes (V : C) :
    snakeFirst (HasRightDual.exact (X := V)) = 𝟙 V ∧
    snakeSecond (HasRightDual.exact (X := V)) = 𝟙 (Vᘁ) ∧
    snakeFirst (oppositeChosen (j.val.app V)) = 𝟙 (Vᘁ) ∧
    snakeSecond (oppositeChosen (j.val.app V)) = 𝟙 V :=
  chosen_four_snakes _

/-- Lemma 7E.6 on an arbitrary diagram coupon, including morphisms of sums. -/
theorem pivotal_double_turn {V W : C} (f : V ⟶ W) :
    f ≫ j.val.hom.app W = j.val.hom.app V ≫ (fᘁ)ᘁ := j.val.hom.naturality f

/-- Removing both pivotal boundary identifications recovers the original coupon. -/
theorem pivotal_full_turn {V W : C} (f : V ⟶ W) :
    j.val.hom.app V ≫ (fᘁ)ᘁ ≫ j.val.inv.app W = f := by
  rw [← Category.assoc, ← pivotal_double_turn χ j f, Category.assoc]
  simp

end TYSemigroups.Diagram.ErasedWord
