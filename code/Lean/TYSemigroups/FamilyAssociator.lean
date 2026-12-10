import TYSemigroups.FamilyReassociation
import TYSemigroups.SimpleAssociator

/-! The §5A associator, with the three exterior roots and their copies retained. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

open CategoryTheory

noncomputable def familyAssociatorBlock (X Y Z : ChannelFamily (Option S) k) (t : Option S) :
    ((familyTensor I (familyTensor I X Y) Z).index t → k) ≃ₗ[k]
      ((familyTensor I X (familyTensor I Y Z)).index t → k) :=
  (Finsupp.linearEquivFunOnFinite k k _).symm.trans <|
    (liftChannelEquiv I (simpleAssociator I χ hτ) X.index Y.index Z.index t).trans
      (Finsupp.linearEquivFunOnFinite k k _)

noncomputable def familyAssociator (X Y Z : ChannelFamily (Option S) k) :
    familyTensor I (familyTensor I X Y) Z ≅ familyTensor I X (familyTensor I Y Z) where
  hom t := (familyAssociatorBlock I χ hτ X Y Z t).toLinearMap
  inv t := (familyAssociatorBlock I χ hτ X Y Z t).symm.toLinearMap
  hom_inv_id := by
    funext t
    change (familyAssociatorBlock I χ hτ X Y Z t).symm.toLinearMap.comp (familyAssociatorBlock I χ hτ X Y Z t).toLinearMap = LinearMap.id
    exact LinearMap.ext fun v => (familyAssociatorBlock I χ hτ X Y Z t).symm_apply_apply v
  inv_hom_id := by
    funext t
    change (familyAssociatorBlock I χ hτ X Y Z t).toLinearMap.comp (familyAssociatorBlock I χ hτ X Y Z t).symm.toLinearMap = LinearMap.id
    exact LinearMap.ext fun v => (familyAssociatorBlock I χ hτ X Y Z t).apply_symm_apply v

end TYSemigroups.Diagram
