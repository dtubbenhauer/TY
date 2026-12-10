import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-! Pivotal closures for the convention in (7B.1). Cyclicity follows from
sliding a map past the chosen cup and then past the opposite cap. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Close the right end of the coupon using the specified component of the pivot. -/
def right {X : C} [HasRightDual X] [HasRightDual (Xᘁ)]
    (j : X ≅ (Xᘁ)ᘁ) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ) ≫ (f ≫ j.hom) ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)

/-- The opposite closure uses the inverse pivotal component. -/
def left {X : C} [HasRightDual X] [HasRightDual (Xᘁ)]
    (j : X ≅ (Xᘁ)ᘁ) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (j.inv ≫ f) ≫ ε_ X (Xᘁ)

variable {X Y : C} [HasRightDual X] [HasRightDual (Xᘁ)] [HasRightDual Y] [HasRightDual (Yᘁ)]
    (jX : X ≅ (Xᘁ)ᘁ) (jY : Y ≅ (Yᘁ)ᘁ) (f : X ⟶ Y) (g : Y ⟶ X)

theorem right_cyclic (hf : f ≫ jY.hom = jX.hom ≫ (fᘁ)ᘁ) :
    right jX (f ≫ g) = right jY (g ≫ f) := by
  unfold right
  simp only [Category.assoc, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (η_ X _) (f ▷ _), ← coevaluation_comp_rightAdjointMate f,
    Category.assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← rightAdjointMate_comp_evaluation (fᘁ)]
  simp only [← comp_whiskerRight_assoc, ← hf, Category.assoc]

theorem left_cyclic (hg : g ≫ jX.hom = jY.hom ≫ (gᘁ)ᘁ) :
    left jX (f ≫ g) = left jY (g ≫ f) := by
  have h : (gᘁ)ᘁ ≫ jX.inv = jY.inv ≫ g := by
    apply (cancel_epi jY.hom).mp
    simp only [← Category.assoc, ← hg, Iso.hom_inv_id, Category.id_comp]
    simp
  unfold left
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← rightAdjointMate_comp_evaluation g, whisker_exchange_assoc, whisker_exchange_assoc,
    ← Category.assoc, ← coevaluation_comp_rightAdjointMate (gᘁ), Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp [← Category.assoc, h]

section Linear
variable {R : Type*} [CommSemiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The right closure is linear in the diagram being closed. -/
def rightLinear (j : X ≅ (Xᘁ)ᘁ) : (X ⟶ X) →ₗ[R] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := right j
  map_add' f g := by simp [right, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r f := by simp [right]

/-- The left closure is linear in the diagram being closed. -/
def leftLinear (j : X ≅ (Xᘁ)ᘁ) : (X ⟶ X) →ₗ[R] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := left j
  map_add' f g := by simp [left, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r f := by simp [left]

end Linear
end TYSemigroups.PivotalTrace
