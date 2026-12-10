import TYSemigroups.AmbientPivotalTrace
import TYSemigroups.LocalDoubleDual

/-! Local closures on the full subcategory of the ambient diagrams. Compute
the coupon on a group-labelled representative, take its ordinary categorical
closure, then include the resulting endomorphism of the local unit strand.
Cyclicity proves agreement with closure on every included representative. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "K" => Mat_ (ErasedWord.Object (globalRelations J χ τ))
local notation "F" => sumInclusion I χ H
local notation "C" => LocalImage I χ H
local notation "E" => Functor.asEquivalence (Functor.toEssImage F)
local notation "B" => closureBoundary I χ (τ := τ)
noncomputable local instance sourceMon : MonoidalCategory K := ErasedWord.additiveMonoidalCategory J χ H
noncomputable local instance sourceRigid : RigidCategory K := ErasedWord.groupIdealAdditiveRigid χ H

/-- Use a local representative of the ambient coupon, close on the right, and
include the result at the actual ambient black strand labelled by e. -/
noncomputable def includedRightTrace (j : ErasedWord.LocalPivotalStructure χ H) {X : C}
    (f : X.obj ⟶ X.obj) : B ⟶ B :=
  (F).map (PivotalTrace.right (j.val.app ((E).inverse.obj X))
    ((E).inverse.map ((F).essImage.ι.preimage f)))

/-- The same closure with the opposite orientation. -/
noncomputable def includedLeftTrace (j : ErasedWord.LocalPivotalStructure χ H) {X : C}
    (f : X.obj ⟶ X.obj) : B ⟶ B :=
  (F).map (PivotalTrace.left (j.val.app ((E).inverse.obj X))
    ((E).inverse.map ((F).essImage.ι.preimage f)))

private theorem inverse_included {X : K} (f : X ⟶ X) :
    (E).inverse.map ((F).essImage.ι.preimage (X := (F).toEssImage.obj X) (Y := (F).toEssImage.obj X) ((F).map f)) =
      ((E).unitIso.app X).inv ≫ f ≫ ((E).unitIso.app X).hom := by
  change (E).inverse.map ((F).essImage.ι.preimage ((F).essImage.ι.map ((F).toEssImage.map f))) = _
  rw [Functor.preimage_map]
  exact (((E).unitIso.app X).inv_comp_eq.mpr ((E).unitIso.hom.naturality f)).symm

/-- On a group-labelled object this agrees with including the original right closure. -/
theorem includedRightTrace_map (j : ErasedWord.LocalPivotalStructure χ H) {X : K} (f : X ⟶ X) :
    includedRightTrace I χ j (X := (F).toEssImage.obj X) ((F).map f) =
      (F).map (PivotalTrace.right (j.val.app X) f) := by
  unfold includedRightTrace
  rw [inverse_included I χ]
  apply (F).congr_map
  let i := (E).unitIso.app X
  have h := PivotalTrace.right_cyclic (j.val.app _) (j.val.app X) i.inv (f ≫ i.hom) (j.val.hom.naturality i.inv)
  simpa [i] using h

/-- On a group-labelled object this agrees with including the original left closure. -/
theorem includedLeftTrace_map (j : ErasedWord.LocalPivotalStructure χ H) {X : K} (f : X ⟶ X) :
    includedLeftTrace I χ j (X := (F).toEssImage.obj X) ((F).map f) =
      (F).map (PivotalTrace.left (j.val.app X) f) := by
  unfold includedLeftTrace
  rw [inverse_included I χ]
  apply (F).congr_map
  let i := (E).unitIso.app X
  have h := PivotalTrace.left_cyclic (j.val.app _) (j.val.app X) i.inv (f ≫ i.hom) (j.val.hom.naturality (f ≫ i.hom))
  simpa [i] using h

end TYSemigroups.Diagram.IdealRelabelling
