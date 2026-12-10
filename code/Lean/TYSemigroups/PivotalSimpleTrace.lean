import TYSemigroups.PivotalTrace
import TYSemigroups.PivotalSigns

/-! Compare the chosen bidual with two mutually dual simples. This comparison
keeps track of the change from the strand cups to the cups of a chosen rigid
structure. Both changes of dual cancel in a closed trace. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {C : Type*} [Category C] [MonoidalCategory C]

private theorem iso_cap {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    (rightDualIso p q).hom ▷ X ≫ q.evaluation' = p.evaluation' := by
  simpa using @rightAdjointMate_comp_evaluation C _ _ X X {rightDual := Z, exact := q} {rightDual := Y, exact := p} (𝟙 X)

private theorem cup_iso {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    p.coevaluation' ≫ X ◁ (rightDualIso p q).hom = q.coevaluation' := by
  simpa using @coevaluation_comp_rightAdjointMate C _ _ X X {rightDual := Z, exact := q} {rightDual := Y, exact := p} (𝟙 X)

variable {X Y : C} [HasRightDual X] [HasRightDual (Xᘁ)]
variable (p : ExactPairing X Y) (q : ExactPairing Y X)

private def oppositePair : ExactPairing (Xᘁ) X :=
  @exactPairingCongrLeft C _ _ (Xᘁ) Y X q
    (rightDualIso p (HasRightDual.exact (X := X))).symm

/-- The bidual identification in coordinates given by the two strand pairings. -/
def pairBidual : X ≅ (Xᘁ)ᘁ :=
  rightDualIso (oppositePair p q) (HasRightDual.exact (X := Xᘁ))

theorem right_pairBidual_id :
    right (pairBidual p q) (𝟙 X) = p.coevaluation' ≫ q.evaluation' := by
  let hX := HasRightDual.exact (X := X)
  let hY := HasRightDual.exact (X := Xᘁ)
  let u := rightDualIso p hX
  change hX.coevaluation' ≫ (𝟙 X ≫ (rightDualIso (oppositePair p q) hY).hom) ▷ Xᘁ ≫ hY.evaluation' = _
  rw [Category.id_comp, iso_cap, ← cup_iso p hX]
  change (p.coevaluation' ≫ X ◁ u.hom) ≫ X ◁ u.inv ≫ _ = _
  simp
  rfl

theorem left_pairBidual_id :
    left (pairBidual p q) (𝟙 X) = q.coevaluation' ≫ p.evaluation' := by
  let hX := HasRightDual.exact (X := X)
  let hY := HasRightDual.exact (X := Xᘁ)
  let u := rightDualIso p hX
  let v := rightDualIso (oppositePair p q) hY
  change hY.coevaluation' ≫ (Xᘁ) ◁ (v.inv ≫ 𝟙 X) ≫ hX.evaluation' = _
  rw [Category.comp_id, ← cup_iso (oppositePair p q) hY]
  change ((oppositePair p q).coevaluation' ≫ (Xᘁ) ◁ v.hom) ≫ (Xᘁ) ◁ v.inv ≫ hX.evaluation' = _
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  change (q.coevaluation' ≫ (rightDualIso p hX).hom ▷ X) ≫ hX.evaluation' = _
  rw [Category.assoc, iso_cap]

section Linear
variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Multiply a chosen bidual identification by an invertible scalar. -/
def scaledIso {V W : C} (z : kˣ) (i : V ≅ W) : V ≅ W where
  hom := (z : k) • i.hom
  inv := (↑z⁻¹ : k) • i.inv
  hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]

theorem right_scaled_id (z : kˣ) :
    right (scaledIso z (pairBidual p q)) (𝟙 X) = (z : k) • (p.coevaluation' ≫ q.evaluation') := by
  rw [← right_pairBidual_id p q]
  simp [right, scaledIso]

theorem left_scaled_id (z : kˣ) :
    left (scaledIso z (pairBidual p q)) (𝟙 X) = (↑z⁻¹ : k) • (q.coevaluation' ≫ p.evaluation') := by
  rw [← left_pairBidual_id p q]
  simp [left, scaledIso]

end Linear
end TYSemigroups.PivotalTrace
