import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.EssentialImage

/-! The full subcategory of objects isomorphic to a labelled diagram.
Transport sends the unit to the image of the specified unit. -/

open CategoryTheory
open scoped MonoidalCategory

namespace TYSemigroups.RigidImage

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    (F : C ⥤ D) [F.Full] [F.Faithful]

noncomputable abbrev monoidal : MonoidalCategory F.EssImageSubcategory :=
  Monoidal.transport F.toEssImage.asEquivalence

/-- A rigid category identifies with its full essential image, with unit the
image of its unit. This makes sense even if its ambient category has no unit. -/
noncomputable def rigid [RigidCategory C] :
    letI := monoidal F
    RigidCategory F.EssImageSubcategory := by
  let E := F.toEssImage.asEquivalence
  exact rigidCategoryOfEquivalence (C := Monoidal.Transported E) (D := C) (Monoidal.equivalenceTransported E).symm.toAdjunction

theorem unit_obj :
    letI := monoidal F
    F.essImage.ι.obj (𝟙_ F.EssImageSubcategory) = F.obj (𝟙_ C) := rfl

end TYSemigroups.RigidImage
