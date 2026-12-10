import TYSemigroups.PivotalTrace
import TYSemigroups.PivotalDoubleDual

/-! The categorical right dimension of a tensor product is multiplicative.
Both comparisons used to construct the chosen double dual cancel in the
closure, leaving two nested loops. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace
open Pivotal PairedTriple

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem change_pairs {X A B Y Z : C} (p : ExactPairing X A) (p' : ExactPairing A B)
    (q : ExactPairing X Y) (q' : ExactPairing Y Z) (f : X ⟶ B) :
    q.coevaluation' ≫ (f ≫ mate q' p' (mate p q (𝟙 X))) ▷ Y ≫ q'.evaluation' =
      p.coevaluation' ≫ f ▷ A ≫ p'.evaluation' := by
  let m := mate p q (𝟙 X)
  have h₁ : q.coevaluation' ≫ X ◁ m = p.coevaluation' := by
    simpa using @coevaluation_comp_rightAdjointMate C _ _ X X
      (@HasRightDual.mk C _ _ X A p) (@HasRightDual.mk C _ _ X Y q) (𝟙 X)
  have h₂ : mate q' p' m ▷ Y ≫ q'.evaluation' = B ◁ m ≫ p'.evaluation' :=
    Slides.mate q' p' m
  change q.coevaluation' ≫ (f ≫ mate q' p' m) ▷ Y ≫ q'.evaluation' = _
  rw [comp_whiskerRight, Category.assoc, h₂, ← whisker_exchange_assoc,
    ← Category.assoc, h₁]

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem nested_trace (P Q : PairedTriple C)
    (f : P.base ⟶ P.bidual) (g : Q.base ⟶ Q.bidual) (b : k)
    (hg : Q.first.coevaluation' ≫ g ▷ Q.dual ≫ Q.second.evaluation' = b • 𝟙 _) :
    (P.tensor Q).first.coevaluation' ≫ (f ⊗ g) ▷ (Q.dual ⊗ P.dual) ≫
      (P.tensor Q).second.evaluation' =
      b • (P.first.coevaluation' ≫ f ▷ P.dual ≫ P.second.evaluation') := by
  dsimp only [PairedTriple.tensor, nested, tensorExactPairing, ExactPairing.coevaluation,
    ExactPairing.evaluation]
  calc
    _ = P.first.coevaluation' ⊗≫ (P.base ◁ (Q.first.coevaluation' ≫ g ▷ Q.dual)) ▷ P.dual ⊗≫
        ((f ▷ (Q.bidual ⊗ Q.dual) ≫ P.bidual ◁ Q.second.evaluation') ▷ P.dual) ⊗≫
        P.second.evaluation' := by rw [tensorHom_def']; monoidal
    _ = P.first.coevaluation' ⊗≫
        (P.base ◁ (Q.first.coevaluation' ≫ g ▷ Q.dual ≫ Q.second.evaluation')) ▷ P.dual ⊗≫
        (f ▷ P.dual ≫ P.second.evaluation') := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [hg]
      simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, monoidalComp,
        Linear.smul_comp, Linear.comp_smul]
      congr 1
      monoidal

/-- The tensor product of arbitrary objects with scalar right dimensions.
The pivotal tensor axiom is applied to the actual twice-bent comparison. -/
theorem right_tensor_dimension [RightRigidCategory C] (j : Pivotal.Structure C)
    (X Y : C) (a b : k) (hx : right (j.1.app X) (𝟙 X) = a • 𝟙 _)
    (hy : right (j.1.app Y) (𝟙 Y) = b • 𝟙 _) :
    right (j.1.app (X ⊗ Y)) (𝟙 _) = (a * b) • 𝟙 _ := by
  haveI := j.2
  have tens := NatTrans.IsMonoidal.tensor (τ := j.1.hom) X Y
  change 𝟙 _ ≫ j.1.hom.app (X ⊗ Y) =
    (j.1.hom.app X ⊗ j.1.hom.app Y) ≫ (tensorComparison X Y).hom at tens
  rw [Category.id_comp] at tens
  unfold right at hx hy ⊢
  change (chosen X).first.coevaluation' ≫ (𝟙 X ≫ j.1.hom.app X) ▷ (chosen X).dual ≫ (chosen X).second.evaluation' = _ at hx
  change (chosen Y).first.coevaluation' ≫ (𝟙 Y ≫ j.1.hom.app Y) ▷ (chosen Y).dual ≫ (chosen Y).second.evaluation' = _ at hy
  simp only [Category.id_comp] at hx hy ⊢
  change _ ≫ j.1.hom.app (X ⊗ Y) ▷ _ ≫ _ = _
  rw [tens]
  let P := (chosen X).tensor (chosen Y)
  let Q := chosen (X ⊗ Y)
  change Q.first.coevaluation' ≫ (_ ≫ mate Q.second P.second (mate P.first Q.first (𝟙 _))) ▷ _ ≫
    Q.second.evaluation' = _
  rw [change_pairs P.first P.second Q.first Q.second]
  refine (nested_trace (chosen X) (chosen Y) (j.1.hom.app X) (j.1.hom.app Y) b hy).trans ?_
  rw [hx, smul_smul, mul_comm]

end TYSemigroups.PivotalTrace
