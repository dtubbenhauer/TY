import TYSemigroups.MonoidTargetTriangle
import TYSemigroups.TargetPentagon
import Mathlib.CategoryTheory.Monoidal.Category

/-! The monoidal structure for normalized TY data on a finite monoid's
root-graded families. Its tensor, unitors and associator are the explicit
vertex maps and changes of basis of §5A. -/

namespace TYSemigroups.Diagram

universe u
open CategoryTheory

variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

/-- The target monoidal category of Theorem 5D.3 for an ambient monoid.
Its unit is the simple in the ambient global degree `1`. -/
noncomputable def familyMonoidalCategory : MonoidalCategory (ChannelFamily.{u} (Option S) k) where
  tensorObj := familyTensor I
  whiskerLeft X {Y Z} g := familyTensorMap I (𝟙 X) g
  whiskerRight {X Z} f Y := familyTensorMap I f (𝟙 Y)
  tensorHom {X Y Z W} f g := familyTensorMap I f g
  tensorUnit := familyUnit.{u,0} S k
  associator := familyAssociator I χ hτ
  leftUnitor := familyLeftUnitor.{u,0} I
  rightUnitor := familyRightUnitor.{u,0} I
  tensorHom_def {X Y Z W} f g := by
    change familyTensorMap I f g = familyTensorMap I f (𝟙 _) ≫ familyTensorMap I (𝟙 _) g
    rw [← familyTensorMap_comp, Category.comp_id, Category.id_comp]
  tensor_id := familyTensorMap_id I
  tensor_comp := familyTensorMap_comp I
  whiskerLeft_id := familyTensorMap_id I
  id_whiskerRight := familyTensorMap_id I
  associator_naturality := familyAssociator_natural I χ hτ
  leftUnitor_naturality := familyLeftUnitor_natural.{u,0} I
  rightUnitor_naturality := familyRightUnitor_natural.{u,0} I
  triangle := familyTriangle.{u,0} I χ hτ
  pentagon := familyAssociator_pentagon I χ hτ

end TYSemigroups.Diagram
