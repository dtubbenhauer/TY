import TYSemigroups.UnitTriangle
import TYSemigroups.SimpleComponents
import TYSemigroups.FamilyAssociator

/-! The normalized TY associator and the two canonical global unitors
satisfy the triangle in the category of ambient graded families. -/
namespace TYSemigroups.Diagram
universe u v
open CategoryTheory

variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

omit [Fintype S] in
/-- The normalized associator fixes the sole channel when the middle label
is the ambient identity. -/
theorem simpleAssociator_global_middle {x z t : Option S} (h : t ∈ outputs I x z) :
    simpleAssociator I χ hτ x (some 1) z t (Finsupp.single (leftUnitIntermediate I h) 1) =
      Finsupp.single (rightUnitIntermediate I h) 1 := by
  classical
  ext r
  have hr : r = rightUnitIntermediate I h := Subtype.ext (Subtype.ext
    ((outputs_global_left I z r.val.val).mp r.val.property))
  subst r
  rw [simpleAssociator_black I χ hτ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    (recoupling_global_middle I χ τ x z t (leftUnitIntermediate I h) (rightUnitIntermediate I h)).1,
    Finsupp.single_eq_same]

/-- Inserting the global unit to the right of X then reassociating is
inserting it to the left of Z. -/
theorem familyTriangle_insert (X Z : ChannelFamily.{max u v} (Option S) k) :
    familyTensorMap I (familyRightUnitor I X).inv (𝟙 Z) ≫
      (familyAssociator I χ hτ X (familyUnit.{u,v} S k) Z).hom =
        familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).inv := by
  funext t
  apply LinearMap.ext
  intro w
  exact triangle_of_middle_unit I (simpleAssociator I χ hτ)
    (simpleAssociator_global_middle I χ hτ) X Z t w

/-- Mac Lane's triangle with the explicitly normalized §5A associator. -/
theorem familyTriangle (X Z : ChannelFamily.{max u v} (Option S) k) :
    (familyAssociator I χ hτ X (familyUnit.{u,v} S k) Z).hom ≫
       familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).hom =
       familyTensorMap I (familyRightUnitor I X).hom (𝟙 Z) := by
  have rightPair :
      familyTensorMap I (familyRightUnitor I X).hom (𝟙 Z) ≫
        familyTensorMap I (familyRightUnitor I X).inv (𝟙 Z) = 𝟙 _ := by
    rw [← familyTensorMap_comp, Iso.hom_inv_id, Category.comp_id, familyTensorMap_id]
  have leftPair :
      familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).inv ≫
        familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).hom = 𝟙 _ := by
    rw [← familyTensorMap_comp, Iso.inv_hom_id, Category.comp_id, familyTensorMap_id]
  have rel := congrArg (fun h => familyTensorMap I (familyRightUnitor I X).hom (𝟙 Z) ≫ h)
    (familyTriangle_insert I χ hτ X Z)
  dsimp only at rel
  rw [← Category.assoc, rightPair, Category.id_comp] at rel
  rw [rel, Category.assoc, leftPair, Category.comp_id]

end TYSemigroups.Diagram
