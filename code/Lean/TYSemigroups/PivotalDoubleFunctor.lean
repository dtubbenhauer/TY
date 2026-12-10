import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! The double dual on maps uses two successive mates for the chosen right
dual pairs. The paper's coevaluation has target X ⊗ X*. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable (C : Type*) [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Apply the chosen right dual twice. -/
def doubleDual : C ⥤ C where
  obj X := (Xᘁ)ᘁ
  map f := (fᘁ)ᘁ
  map_id X := by simp
  map_comp f g := by simp [comp_rightAdjointMate]

end TYSemigroups.Pivotal
