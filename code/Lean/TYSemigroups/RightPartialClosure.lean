import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! The partially closed coupon and naturality in the open boundary. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace
variable {C : Type*} [Category C] [MonoidalCategory C]
    {M N : C} (cup : 𝟙_ C ⟶ M ⊗ N) (cap : M ⊗ N ⟶ 𝟙_ C)

/-- Close the last input and output using a specified cup and opposite cap. -/
def partialClosure {X Y : C} (f : X ⊗ M ⟶ Y ⊗ M) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ cup ≫ (α_ X M N).inv ≫ f ▷ N ≫
    (α_ Y M N).hom ≫ Y ◁ cap ≫ (ρ_ Y).hom

/-- A fusion or splitting before or after the open boundary slides out of the bend. -/
theorem partial_outer {X X' Y Y' : C} (p : X' ⟶ X) (f : X ⊗ M ⟶ Y ⊗ M) (i : Y ⟶ Y') :
    partialClosure cup cap (p ▷ M ≫ f ≫ i ▷ M) = p ≫ partialClosure cup cap f ≫ i := by
  unfold partialClosure
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← associator_inv_naturality_left_assoc, ← whisker_exchange_assoc,
    whisker_exchange, rightUnitor_naturality, rightUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc]
  
/-- Closing an unchanged red strand inserts its loop on the remaining boundary. -/
theorem partial_whisker {X Y : C} (f : X ⟶ Y) :
    partialClosure cup cap (f ▷ M) = f ≫ (ρ_ Y).inv ≫ Y ◁ (cup ≫ cap) ≫ (ρ_ Y).hom := by
  unfold partialClosure
  simp only [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]

end TYSemigroups.PivotalTrace
