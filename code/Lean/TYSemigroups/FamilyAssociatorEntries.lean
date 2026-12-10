import TYSemigroups.FamilyAssociator
import TYSemigroups.SimpleAssociatorEntries

/-! The §5A coefficients in the associator used by the categorical equivalence. -/
namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

private theorem coordinates_symm_basis (B : Type*) [Fintype B] (i : B) :
    (Finsupp.linearEquivFunOnFinite k k B).symm (Pi.basisFun k B i) = Finsupp.single i 1 := by
  classical
  apply (Finsupp.linearEquivFunOnFinite k k B).injective
  rw [LinearEquiv.apply_symm_apply, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]

/-- One column of the categorical associator. All three external simple labels
and their multiplicity indices stay fixed under recoupling. -/
theorem familyAssociator_column (X Y Z : ChannelFamily (Option S) k) {x y z t : Option S}
    (i : X.index x) (j : Y.index y) (m : Z.index z) (a : LeftChannel I x y z t) :
    (familyAssociator I χ hτ X Y Z).hom t (Pi.basisFun k _ (leftTripleCopy I i j m a)) =
      Finsupp.linearEquivFunOnFinite k k _
        (Finsupp.lmapDomain k k (rightTripleCopy I i j m)
          (simpleAssociator I χ hτ x y z t (Finsupp.single a 1))) := by
  change Finsupp.linearEquivFunOnFinite k k _ (liftChannelMap I
    (fun x y z t => (simpleAssociator I χ hτ x y z t).toLinearMap) t
    ((Finsupp.linearEquivFunOnFinite k k _).symm (Pi.basisFun k _ (leftTripleCopy I i j m a)))) = _
  rw [coordinates_symm_basis]
  rw [show Finsupp.single (leftTripleCopy I i j m a) (1 : k) =
    Finsupp.lmapDomain k k (leftTripleCopy I i j m) (Finsupp.single a 1) by simp,
    liftChannelMap_vertex]
  rfl

/-- Entry of the categorical associator, with left channel `a` as source
column and right channel `b` as target row. -/
theorem familyAssociator_entry (X Y Z : ChannelFamily (Option S) k) {x y z t : Option S}
    (i : X.index x) (j : Y.index y) (m : Z.index z) (a : LeftChannel I x y z t)
    (b : RightChannel I x y z t) :
    (familyAssociator I χ hτ X Y Z).hom t (Pi.basisFun k _ (leftTripleCopy I i j m a))
        (rightTripleCopy I i j m b) =
      ChannelKernels.forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
        (localLabel I t) (localLabel I a.val.val) (localLabel I b.val.val) := by
  classical
  have hinj : Function.Injective (rightTripleCopy (t := t) I i j m) := by
    intro p q eq
    exact Subtype.ext (Subtype.ext (congrArg FusionCopies.rightRoot eq))
  rw [familyAssociator_column]
  change (Finsupp.mapDomain (rightTripleCopy I i j m) _) (rightTripleCopy I i j m b) = _
  rw [Finsupp.mapDomain_apply hinj]
  exact simpleAssociator_entry I χ hτ x y z t a b

/-- The inverse column preserves the three multiplicity indices as well. -/
theorem familyAssociator_inverse_column (X Y Z : ChannelFamily (Option S) k) {x y z t : Option S}
    (i : X.index x) (j : Y.index y) (m : Z.index z) (b : RightChannel I x y z t) :
    (familyAssociator I χ hτ X Y Z).inv t (Pi.basisFun k _ (rightTripleCopy I i j m b)) =
      Finsupp.linearEquivFunOnFinite k k _
        (Finsupp.lmapDomain k k (leftTripleCopy I i j m)
          ((simpleAssociator I χ hτ x y z t).symm (Finsupp.single b 1))) := by
  change Finsupp.linearEquivFunOnFinite k k _ (liftReverseMap I
    (fun x y z t => (simpleAssociator I χ hτ x y z t).symm.toLinearMap) t
    ((Finsupp.linearEquivFunOnFinite k k _).symm (Pi.basisFun k _ (rightTripleCopy I i j m b)))) = _
  rw [coordinates_symm_basis]
  rw [show Finsupp.single (rightTripleCopy I i j m b) (1 : k) =
    Finsupp.lmapDomain k k (rightTripleCopy I i j m) (Finsupp.single b 1) by simp,
    liftReverseMap_vertex]
  rfl

/-- With three red inputs, the inverse associator has row `a` in the left
bracketing, column `b` in the right bracketing and coefficient τχ(a,b). -/
theorem familyAssociator_inverseFourier (X Y Z : ChannelFamily (Option S) k)
    (i : X.index none) (j : Y.index none) (m : Z.index none) (a b : A) :
    (familyAssociator I χ hτ X Y Z).inv none
        (Pi.basisFun k _ (rightTripleCopy I i j m (redRightChannel I b)))
        (leftTripleCopy I i j m (redLeftChannel I a)) =
      χ.inverseFourier τ a b := by
  classical
  have hinj : Function.Injective (leftTripleCopy (t := none) I i j m) := by
    intro p q eq
    exact Subtype.ext (Subtype.ext (congrArg FusionCopies.leftRoot eq))
  rw [familyAssociator_inverse_column]
  change (Finsupp.mapDomain (leftTripleCopy I i j m) _) (leftTripleCopy I i j m (redLeftChannel I a)) = _
  rw [Finsupp.mapDomain_apply hinj]
  exact simpleAssociator_inverseFourier I χ hτ a b

end TYSemigroups.Diagram
