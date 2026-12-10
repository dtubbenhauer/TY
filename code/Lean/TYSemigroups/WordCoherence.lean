import TYSemigroups.TensorRealization
import TYSemigroups.AssociatorGraft
import TYSemigroups.FamilyReassociation

/-! Associativity of the comparison from fused channel spaces to fixed combs.
The target associator acts at the child roots, with the three copies fixed.
The source associator transports the flat boundary by associativity of append. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "μ" => tensorComparison I χ hτ
local notation "R" => realizeBlock I χ hτ
attribute [local instance] CombFamily.finiteIndex

/-- Coordinate transport along equality of flat boundary words. -/
def castCopies {U V : Word S} (e : U = V) (t : Option S) :
    ((fixedComb D).Index U t →₀ k) ≃ₗ[k] ((fixedComb D).Index V t →₀ k) := by
  cases e
  exact LinearEquiv.refl _ _

theorem realize_castCopies {U V : Word S} (e : U = V) (t : Option S) (v : (fixedComb D).Index U t →₀ k) :
    R V t (castCopies I χ e t v) = castQ rfl e (R U t v) := by cases e; rfl

/-- The existing tensor comparison on ordinary finite coordinate vectors. -/
noncomputable def tensorPiComparison (U V : Word S) :
    TreeBasis.BlockHom k (FusionCopies I ((fixedComb D).Index U) ((fixedComb D).Index V))
      ((fixedComb D).Index (U.append V)) := fun t =>
  (Finsupp.linearEquivFunOnFinite k k _).toLinearMap.comp <|
    (μ U V t).toLinearMap.comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap

private theorem split_tensorPi (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    splitVector I χ hτ (U.append V) t
      (tensorPiComparison I χ hτ U V t (Pi.basisFun k _ c)) =
      compQ D (ofRaw D (Raw.incl c.leftRoot c.rightRoot ⟨t,c.allowed⟩))
        (tensorQ D ((fixedComb D).J (U := U) c.leftTree) ((fixedComb D).J (U := V) c.rightTree)) := by
  classical
  change R _ t ((Finsupp.linearEquivFunOnFinite k k _).symm
    ((Finsupp.linearEquivFunOnFinite k k _) (μ U V t ((Finsupp.linearEquivFunOnFinite k k _).symm _)))) = _
  rw [LinearEquiv.symm_apply_apply, Pi.basisFun_apply, Finsupp.linearEquivFunOnFinite_symm_single,
    realize_tensorComparison]

omit [Fintype S] in
private theorem tensorCopies_generator {X Y X' Y' : Option S → Type*}
    [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] [∀ r, Fintype (X' r)] [∀ r, Fintype (Y' r)]
    (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') (t : Option S)
    (c : FusionCopies I X Y t) :
    tensorCopiesMap I f g t (Finsupp.single c 1) =
      fusionVector I c.allowed (f _ (Pi.basisFun k _ c.leftTree)) (g _ (Pi.basisFun k _ c.rightTree)) := by
  rw [tensorCopiesMap, Finsupp.linearCombination_single, one_smul]

/-- The route that combines the left child pair first. -/
noncomputable def compareLeft (U V W : Word S) (t : Option S) :
    (FusionCopies I (FusionCopies I ((fixedComb D).Index U) ((fixedComb D).Index V))
      ((fixedComb D).Index W) t →₀ k) →ₗ[k] ((fixedComb D).Index (U.append (V.append W)) t →₀ k) :=
  (castCopies I χ (Word.append_assoc U V W) t).toLinearMap.comp <|
    (μ (U.append V) W t).toLinearMap.comp <|
      tensorCopiesMap I (tensorPiComparison I χ hτ U V) (fun _ => LinearMap.id) t

/-- The route that combines the right child pair first. -/
noncomputable def compareRight (U V W : Word S) (t : Option S) :
    (FusionCopies I ((fixedComb D).Index U)
      (FusionCopies I ((fixedComb D).Index V) ((fixedComb D).Index W)) t →₀ k) →ₗ[k]
      ((fixedComb D).Index (U.append (V.append W)) t →₀ k) :=
  (μ U (V.append W) t).toLinearMap.comp <|
    tensorCopiesMap I (fun _ => LinearMap.id) (tensorPiComparison I χ hτ V W) t

private theorem realize_left (U V W : Word S) {x y z t : Option S}
    (i : (fixedComb D).Index U x) (j : (fixedComb D).Index V y) (l : (fixedComb D).Index W z)
    (e : LeftChannel I x y z t) :
    R _ t (compareLeft I χ hτ U V W t (Finsupp.single (leftTripleCopy I i j l e) 1)) =
      castQ rfl (Word.append_assoc U V W)
        (compQ D (ofRaw D (Raw.incl e.1.1 z ⟨t,e.2⟩))
          (tensorQ D (compQ D (ofRaw D (Raw.incl x y e.1)) (tensorQ D ((fixedComb D).J i) ((fixedComb D).J j))) ((fixedComb D).J l))) := by
  simp only [compareLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, realize_castCopies,
    tensorCopies_generator, LinearMap.id_apply, realize_tensorComparison_vector, splitVector_basis, split_tensorPi]
  apply congrArg (castQ rfl (Word.append_assoc U V W))
  change R _ t (μ (U.append V) W t (tensorCopiesMap I (tensorPiComparison I χ hτ U V)
    (fun r => (LinearMap.id : ((fixedComb D).Index W r → k) →ₗ[k] _)) t
    (Finsupp.single (leftTripleCopy I i j l e) 1))) = _
  rw [tensorCopies_generator]
  change R _ t (μ (U.append V) W t (fusionVector I e.2
    (tensorPiComparison I χ hτ U V _ (Pi.basisFun k _ ⟨x,y,i,j,e.1.2⟩)) (Pi.basisFun k _ l))) = _
  refine (realize_tensorComparison_vector I χ hτ (U.append V) W e.2
    (tensorPiComparison I χ hτ U V _ (Pi.basisFun k _ ⟨x,y,i,j,e.1.2⟩)) (Pi.basisFun k _ l)).trans ?_
  rw [splitVector_basis, split_tensorPi]

private theorem realize_right (U V W : Word S) {x y z t : Option S}
    (i : (fixedComb D).Index U x) (j : (fixedComb D).Index V y) (l : (fixedComb D).Index W z)
    (a : RightChannel I x y z t →₀ k) :
    R _ t (compareRight I χ hτ U V W t (Finsupp.lmapDomain k k (rightTripleCopy I i j l) a)) =
      (Finsupp.linearCombination k (fun e : RightChannel I x y z t =>
        compQ D (ofRaw D (Raw.incl x e.1.1 ⟨t,e.2⟩))
          (tensorQ D ((fixedComb D).J i) (compQ D (ofRaw D (Raw.incl y z e.1))
            (tensorQ D ((fixedComb D).J j) ((fixedComb D).J l)))))) a := by
  apply DFunLike.congr_fun (f := ((R _ t).comp (compareRight I χ hτ U V W t)).comp
    (Finsupp.lmapDomain k k (rightTripleCopy I i j l))) (g := Finsupp.linearCombination k _) _ a
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  change R _ t (compareRight I χ hτ U V W t (Finsupp.lmapDomain k k (rightTripleCopy I i j l) (Finsupp.single e 1))) = _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, compareRight,
    LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCopies_generator, LinearMap.id_apply,
    realize_tensorComparison_vector, splitVector_basis, split_tensorPi, Finsupp.linearCombination_single,
    one_smul, Finsupp.lsingle_apply]
  change R _ t (μ U (V.append W) t (tensorCopiesMap I
    (fun r => (LinearMap.id : ((fixedComb D).Index U r → k) →ₗ[k] _)) (tensorPiComparison I χ hτ V W) t
    (Finsupp.single (rightTripleCopy I i j l e) 1))) = _
  rw [tensorCopies_generator]
  change R _ t (μ U (V.append W) t (fusionVector I e.2 (Pi.basisFun k _ i)
    (tensorPiComparison I χ hτ V W _ (Pi.basisFun k _ ⟨y,z,j,l,e.1.2⟩)))) = _
  refine (realize_tensorComparison_vector I χ hτ U (V.append W) e.2 (Pi.basisFun k _ i)
    (tensorPiComparison I χ hτ V W _ (Pi.basisFun k _ ⟨y,z,j,l,e.1.2⟩))).trans ?_
  rw [splitVector_basis, split_tensorPi]

/-- Associativity coherence of the strong semigroupal tensorator. The explicit
simple associator is applied independently on each triple of child copies. -/
theorem tensorComparison_assoc (U V W : Word S) (t : Option S) :
    compareLeft I χ hτ U V W t =
      (compareRight I χ hτ U V W t).comp (liftChannelMap I (fun x y z r =>
        (simpleAssociator I χ hτ x y z r).toLinearMap) t) := by
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  rcases c with ⟨o,z,⟨x,y,i,j,h⟩,l,ht⟩
  let e : LeftChannel I x y z t := ⟨⟨o,h⟩,ht⟩
  change compareLeft I χ hτ U V W t (Finsupp.single (leftTripleCopy I i j l e) 1) =
    compareRight I χ hτ U V W t (liftChannelMap I (fun x y z r =>
      (simpleAssociator I χ hτ x y z r).toLinearMap) t (Finsupp.single (leftTripleCopy I i j l e) 1))
  apply realizeBlock_injective I χ hτ _ t
  rw [realize_left, show Finsupp.single (leftTripleCopy I i j l e) (1 : k) =
    Finsupp.lmapDomain k k (leftTripleCopy I i j l) (Finsupp.single e 1) by simp,
    liftChannelMap_vertex, realize_right]
  exact associator_grafted I χ hτ ((fixedComb D).J i) ((fixedComb D).J j) ((fixedComb D).J l) e

end TYSemigroups.Diagram
