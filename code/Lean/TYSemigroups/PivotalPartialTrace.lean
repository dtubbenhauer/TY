import TYSemigroups.RightPartialClosure
import TYSemigroups.PivotalTraceTensor

/-! Partial pivotal closure and compatibility with the full trace. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace
open Pivotal PairedTriple
variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Close the right strand using its chosen cup, the specified bidual
component and the opposite cap. -/
def rightPartial {X X' Y : C} (jY : Y ≅ (Yᘁ)ᘁ) (f : X ⊗ Y ⟶ X' ⊗ Y) : X ⟶ X' :=
  partialClosure (η_ Y (Yᘁ)) (jY.hom ▷ (Yᘁ) ≫ ε_ (Yᘁ) ((Yᘁ)ᘁ)) f

omit [RightRigidCategory C] in
private theorem nested_partial (P Q : PairedTriple C) (f : P.base ⊗ Q.base ⟶ P.base ⊗ Q.base)
    (g : P.base ⟶ P.bidual) (b : Q.base ⟶ Q.bidual) :
    (P.tensor Q).first.coevaluation' ≫ (f ≫ (g ⊗ b)) ▷ (Q.dual ⊗ P.dual) ≫
      (P.tensor Q).second.evaluation' =
      P.first.coevaluation' ≫
      (partialClosure Q.first.coevaluation' (b ▷ Q.dual ≫ Q.second.evaluation') f ≫ g) ▷ P.dual ≫
      P.second.evaluation' := by
  dsimp only [PairedTriple.tensor, nested, tensorExactPairing, ExactPairing.coevaluation,
    ExactPairing.evaluation, partialClosure]
  calc
    _ = P.first.coevaluation' ⊗≫ (P.base ◁ Q.first.coevaluation') ▷ P.dual ⊗≫
        (f ▷ Q.dual ▷ P.dual) ⊗≫
        (P.base ◁ (b ▷ Q.dual)) ▷ P.dual ⊗≫
        ((g ▷ (Q.bidual ⊗ Q.dual) ≫ P.bidual ◁ Q.second.evaluation') ▷ P.dual) ⊗≫
        P.second.evaluation' := by rw [tensorHom_def']; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Closing the right leg first and then the left gives exactly the
categorical trace of the original coupon. -/
theorem right_rightPartial (j : Pivotal.Structure C) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    right (j.val.app X) (rightPartial (j.val.app Y) f) = right (j.val.app (X ⊗ Y)) f := by
  haveI := j.2
  have tens := NatTrans.IsMonoidal.tensor (τ := j.1.hom) X Y
  change 𝟙 _ ≫ j.1.hom.app (X ⊗ Y) =
    (j.1.hom.app X ⊗ j.1.hom.app Y) ≫ (tensorComparison X Y).hom at tens
  rw [Category.id_comp] at tens
  symm
  change _ ≫ (f ≫ j.1.hom.app (X ⊗ Y)) ▷ _ ≫ _ = _
  rw [tens, ← Category.assoc f]
  let P := (chosen X).tensor (chosen Y)
  let Q := chosen (X ⊗ Y)
  change Q.first.coevaluation' ≫ (_ ≫ mate Q.second P.second (mate P.first Q.first (𝟙 _))) ▷ _ ≫
    Q.second.evaluation' = _
  rw [change_pairs P.first P.second Q.first Q.second]
  exact nested_partial (chosen X) (chosen Y) f (j.1.hom.app X) (j.1.hom.app Y)

end TYSemigroups.PivotalTrace
