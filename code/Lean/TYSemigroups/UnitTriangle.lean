import TYSemigroups.UnitRecoupling
import TYSemigroups.FamilyReassociation

/-! The triangle reduces to the component between the two forced
intermediates of a triple whose middle label is the ambient unit. -/

namespace TYSemigroups.Diagram
universe u v
open CategoryTheory

variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S)

private noncomputable abbrev C (B : Type*) [Fintype B] := Finsupp.linearEquivFunOnFinite k k B

private theorem C_basis {B : Type*} [Fintype B] (b : B) :
    C (k := k) B (Finsupp.single b 1) = Pi.basisFun k B b := by
  classical
  rw [C, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]

private theorem C_basis_inv {B : Type*} [Fintype B] (b : B) :
    (C (k := k) B).symm (Pi.basisFun k B b) = Finsupp.single b 1 := by
  rw [← C_basis, LinearEquiv.symm_apply_apply]

/-- Tensor maps carrying specified basis vectors to basis vectors preserve their common fusion copy. -/
theorem familyTensorMap_basis_of_map_basis {X Y X' Y' : ChannelFamily.{max u v} (Option S) k}
    (f : X ⟶ X') (g : Y ⟶ Y') {x y t : Option S} (h : t ∈ outputs I x y)
    (a : X.index x) (b : Y.index y) (a' : X'.index x) (b' : Y'.index y)
    (ha : f x (Pi.basisFun k _ a) = Pi.basisFun k _ a')
    (hb : g y (Pi.basisFun k _ b) = Pi.basisFun k _ b') :
    familyTensorMap I f g t (Pi.basisFun k ((familyTensor I X Y).index t) ⟨x,y,a,b,h⟩) =
      Pi.basisFun k (FusionCopies I X'.index Y'.index t) ⟨x,y,a',b',h⟩ := by
  change C _ (tensorCopiesMap I f g t ((C _).symm (Pi.basisFun k _ _))) = _
  rw [C_basis_inv, tensorCopiesMap, Finsupp.linearCombination_single, one_smul]
  change C _ (fusionVector I h (f x (Pi.basisFun k _ a)) (g y (Pi.basisFun k _ b))) = _
  rw [ha, hb, fusionVector_basis, C_basis]

variable (F : ∀ x y z t, (LeftChannel I x y z t →₀ k) ≃ₗ[k] (RightChannel I x y z t →₀ k))

def leftUnitIntermediate {x z t : Option S} (h : t ∈ outputs I x z) :
    LeftChannel I x (some 1) z t :=
  ⟨⟨x,(outputs_global_right I x x).mpr rfl⟩,h⟩

def rightUnitIntermediate {x z t : Option S} (h : t ∈ outputs I x z) :
    RightChannel I x (some 1) z t :=
  ⟨⟨z,(outputs_global_left I z z).mpr rfl⟩,h⟩

/-- The single normalized simple-unit coefficient implies the triangle on
every graded object, by applying the associator to each external copy. -/
theorem triangle_of_middle_unit
    (unit : ∀ {x z t} (h : t ∈ outputs I x z),
      F x (some 1) z t (Finsupp.single (leftUnitIntermediate I h) 1) =
        Finsupp.single (rightUnitIntermediate I h) 1)
    (X Z : ChannelFamily.{max u v} (Option S) k) (t : Option S) (w : (familyTensor I X Z).index t → k) :
    C _ (liftChannelEquiv I F X.index (familyUnit.{u,v} S k).index Z.index t
      ((C _).symm (familyTensorMap I (familyRightUnitor I X).inv (𝟙 Z) t w))) =
      familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).inv t w := by
  let L := (C (k := k) _).toLinearMap ∘ₗ
    (liftChannelEquiv I F X.index (familyUnit.{u,v} S k).index Z.index t).toLinearMap ∘ₗ
    (C _).symm.toLinearMap ∘ₗ familyTensorMap I (familyRightUnitor I X).inv (𝟙 Z) t
  have H : L = familyTensorMap I (𝟙 X) (familyLeftUnitor I Z).inv t := by
    apply (Pi.basisFun k _).ext
    rintro ⟨x,z,i,j,h⟩
    let g : (familyUnit.{u,v} S k).index (some (1 : S)) := ⟨⟨rfl⟩⟩
    let i' := (rightUnitCopy I X x).symm i
    let j' := (leftUnitCopy I Z z).symm j
    have hi : (familyRightUnitor I X).inv x (Pi.basisFun k _ i) = Pi.basisFun k _ i' := by
      classical
      funext n
      change Pi.basisFun k _ i ((rightUnitCopy I X x) n) = _
      simp [Pi.basisFun_apply, Pi.single_apply, i', Equiv.eq_symm_apply]
    have hj : (familyLeftUnitor I Z).inv z (Pi.basisFun k _ j) = Pi.basisFun k _ j' := by
      classical
      funext n
      change Pi.basisFun k _ j ((leftUnitCopy I Z z) n) = _
      simp [Pi.basisFun_apply, Pi.single_apply, j', Equiv.eq_symm_apply]
    dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [familyTensorMap_basis_of_map_basis I (familyRightUnitor I X).inv (𝟙 Z) h i j i' j hi rfl,
      familyTensorMap_basis_of_map_basis I (𝟙 X) (familyLeftUnitor I Z).inv h i j i j' rfl hj, C_basis_inv, ← C_basis]
    apply congrArg (C _)
    change liftChannelMap I (fun x y z t => (F x y z t).toLinearMap) t
      (Finsupp.single (leftTripleCopy I i g j (leftUnitIntermediate I h)) 1) =
        Finsupp.single (rightTripleCopy I i g j (rightUnitIntermediate I h)) 1
    rw [show Finsupp.single (leftTripleCopy I i g j (leftUnitIntermediate I h)) (1:k) =
      Finsupp.lmapDomain k k (leftTripleCopy I i g j) (Finsupp.single (leftUnitIntermediate I h) 1) by simp]
    rw [liftChannelMap_vertex]
    change Finsupp.lmapDomain k k (rightTripleCopy I i g j)
      (F x (some 1) z t (Finsupp.single (leftUnitIntermediate I h) 1)) = _
    rw [unit h]
    simp
  exact congrArg (fun m : _ →ₗ[k] (FusionCopies I X.index (FusionCopies I (familyUnit.{u,v} S k).index Z.index) t → k) => m w) H

end TYSemigroups.Diagram
