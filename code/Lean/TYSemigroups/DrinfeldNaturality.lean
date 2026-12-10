import TYSemigroups.PivotalSimpleTrace
import TYSemigroups.PivotalDoubleFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The Drinfeld map for the positive braiding and the chosen right duals.
Bending its last leg back down gives the positively crossed cap. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Insert the cup for the dual, reassociate to the left, cross positively
and evaluate. The unitors at both ends are retained. -/
def drinfeldComponent (b : BraidedCategory C) (X : C) : X ⟶ (Xᘁ)ᘁ :=
  tensorRightHomEquiv X (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)
    ((b.braiding X (Xᘁ)).hom ≫ ε_ X (Xᘁ)) ≫ (λ_ _).hom

theorem drinfeldComponent_diagram (b : BraidedCategory C) (X : C) :
    drinfeldComponent b X = (ρ_ X).inv ≫ X ◁ η_ (Xᘁ) ((Xᘁ)ᘁ) ≫
      (α_ X (Xᘁ) ((Xᘁ)ᘁ)).inv ≫ (b.braiding X (Xᘁ)).hom ▷ ((Xᘁ)ᘁ) ≫
      (ε_ X (Xᘁ)) ▷ ((Xᘁ)ᘁ) ≫ (λ_ _).hom := by
  simp only [drinfeldComponent, tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]

theorem drinfeld_cap (b : BraidedCategory C) (X : C) :
    (drinfeldComponent b X) ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) =
      (b.braiding X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
  apply (tensorRightHomEquiv X (Xᘁ) ((Xᘁ)ᘁ) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [drinfeldComponent]

private theorem cap_ext {X V : C} (f g : X ⟶ Vᘁ)
    (h : f ▷ V ≫ ε_ V (Vᘁ) = g ▷ V ≫ ε_ V (Vᘁ)) : f = g := by
  have he := congrArg (tensorRightHomEquiv X V (Vᘁ) (𝟙_ C)) h
  simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at he
  exact (cancel_mono (λ_ _).inv).mp he

/-- Sliding an arbitrary coupon across the crossed cap gives its double mate. -/
theorem drinfeldComponent_natural (b : BraidedCategory C) {X Y : C} (f : X ⟶ Y) :
    f ≫ drinfeldComponent b Y = drinfeldComponent b X ≫ (fᘁ)ᘁ := by
  apply cap_ext
  simp only [comp_whiskerRight, Category.assoc, drinfeld_cap]
  rw [← Category.assoc, b.braiding_naturality_left, Category.assoc,
    ← rightAdjointMate_comp_evaluation, ← Category.assoc, ← b.braiding_naturality_right,
    Category.assoc, ← drinfeld_cap, ← Category.assoc, whisker_exchange, Category.assoc,
    rightAdjointMate_comp_evaluation]

/-- The actual crossed-cup map on every object, natural for every morphism. -/
def drinfeldNat (b : BraidedCategory C) : 𝟭 C ⟶ doubleDual C where
  app := drinfeldComponent b
  naturality _ _ := drinfeldComponent_natural b

omit [RightRigidCategory C] in
private theorem dualIso_cap {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    (rightDualIso p q).hom ▷ X ≫ q.evaluation' = p.evaluation' := by
  simpa using @rightAdjointMate_comp_evaluation C _ _ X X
    {rightDual := Z, exact := q} {rightDual := Y, exact := p} (𝟙 X)

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Read the Drinfeld component in the mutual-pair coordinates used for
the diagrammatic pivot. The input equation is an equality of crossed caps. -/
theorem drinfeldComponent_eq_pairBidual (b : BraidedCategory C) {X Y : C}
    (p : ExactPairing X Y) (q : ExactPairing Y X) (s : k)
    (h : (b.braiding X Y).hom ≫ p.evaluation' = s • q.evaluation') :
    drinfeldComponent b X = s • (PivotalTrace.pairBidual p q).hom := by
  let i := rightDualIso p (HasRightDual.exact (X := X))
  have cap : i.inv ▷ X ≫ p.evaluation' = ε_ X (Xᘁ) := by
    rw [← dualIso_cap p (HasRightDual.exact (X := X)), ← Category.assoc]
    change (i.inv ▷ X ≫ i.hom ▷ X) ≫ _ = _
    simp only [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rfl
  have bid : (PivotalTrace.pairBidual p q).hom ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) =
      X ◁ i.inv ≫ q.evaluation' := dualIso_cap _ _
  apply cap_ext
  rw [drinfeld_cap, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, bid, ← cap,
    ← Category.assoc, ← b.braiding_naturality_right, Category.assoc, h, Linear.comp_smul]

end TYSemigroups.Pivotal
