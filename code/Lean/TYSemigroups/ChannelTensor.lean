import TYSemigroups.FixedBlockComposition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tensor of root-graded channel families

A tensor copy retains the two child roots, the copies in the child objects,
and the admissible fusion vertex. On each such vertex, tensoring graded
morphisms is precisely the Kronecker product of the two child maps.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A]
    (I : GroupIdeal A S)

structure FusionCopies (X Y : Option S → Type*) (t : Option S) where
  leftRoot : Option S
  rightRoot : Option S
  leftTree : X leftRoot
  rightTree : Y rightRoot
  allowed : t ∈ outputs I leftRoot rightRoot

private def fusionCopiesEquiv (X Y : Option S → Type*) (t : Option S) :
    FusionCopies I X Y t ≃
      Σ p : {p : Option S × Option S // t ∈ outputs I p.1 p.2}, X p.1.1 × Y p.1.2 where
  toFun c := ⟨⟨⟨c.leftRoot,c.rightRoot⟩,c.allowed⟩,c.leftTree,c.rightTree⟩
  invFun | ⟨⟨⟨x,y⟩,h⟩,i,j⟩ => ⟨x,y,i,j,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance fusionCopiesFintype [Fintype S] (X Y : Option S → Type*)
    [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] (t : Option S) :
    Fintype (FusionCopies I X Y t) := by
  classical
  exact Fintype.ofEquiv _ (fusionCopiesEquiv I X Y t).symm

variable [Field k]
variable {X Y X' Y' X'' Y'' : Option S → Type*}
  [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] [∀ r, Fintype (X' r)] [∀ r, Fintype (Y' r)]
  [∀ r, Fintype (X'' r)] [∀ r, Fintype (Y'' r)]

/-- Include the ordinary tensor of two vectors at a specified fusion vertex. -/
noncomputable def fusionVector {x y t : Option S} (h : t ∈ outputs I x y) :
    (X x → k) →ₗ[k] (Y y → k) →ₗ[k] (FusionCopies I X Y t →₀ k) :=
  (Pi.basisFun k (X x)).constr k (fun i =>
    (Pi.basisFun k (Y y)).constr k (fun j => Finsupp.single ⟨x,y,i,j,h⟩ 1))

@[simp] theorem fusionVector_basis {x y t : Option S} (h : t ∈ outputs I x y) (i : X x) (j : Y y) :
    fusionVector I h (Pi.basisFun k _ i) (Pi.basisFun k _ j) =
      Finsupp.single (⟨x,y,i,j,h⟩ : FusionCopies I X Y t) 1 := by
  simp only [fusionVector, Basis.constr_basis]

theorem fusionVector_apply {x y t : Option S} (h : t ∈ outputs I x y) (a : X x → k) (b : Y y → k) :
    fusionVector I h a b = ∑ i, ∑ j, (a i * b j) •
      Finsupp.single (⟨x,y,i,j,h⟩ : FusionCopies I X Y t) 1 := by
  nth_rw 1 [← (Pi.basisFun k (X x)).sum_repr a]
  nth_rw 1 [← (Pi.basisFun k (Y y)).sum_repr b]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, Pi.basisFun_repr, fusionVector_basis]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Tensor child morphisms and keep their fusion vertex. -/
noncomputable def tensorCopiesMap (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y')
    (t : Option S) : (FusionCopies I X Y t →₀ k) →ₗ[k] (FusionCopies I X' Y' t →₀ k) :=
  Finsupp.linearCombination k (fun c =>
    fusionVector I c.allowed (f _ (Pi.basisFun k _ c.leftTree)) (g _ (Pi.basisFun k _ c.rightTree)))

theorem tensorCopiesMap_single (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y')
    (t : Option S) (c : FusionCopies I X Y t) :
    tensorCopiesMap I f g t (Finsupp.single c 1) =
      ∑ i, ∑ j, (f _ (Pi.basisFun k _ c.leftTree) i * g _ (Pi.basisFun k _ c.rightTree) j) •
        Finsupp.single (⟨c.leftRoot,c.rightRoot,i,j,c.allowed⟩ : FusionCopies I X' Y' t) 1 := by
  rw [tensorCopiesMap, Finsupp.linearCombination_single, one_smul, fusionVector_apply]

@[simp] theorem tensorCopiesMap_fusionVector (f : TreeBasis.BlockHom k X X')
    (g : TreeBasis.BlockHom k Y Y') {x y t : Option S} (h : t ∈ outputs I x y) (a : X x → k) (b : Y y → k) :
    tensorCopiesMap I f g t (fusionVector I h a b) = fusionVector I h (f _ a) (g _ b) := by
  rw [← (Pi.basisFun k (X x)).sum_repr a, ← (Pi.basisFun k (Y y)).sum_repr b]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    fusionVector_basis, tensorCopiesMap, Finsupp.linearCombination_single, one_smul]

theorem tensorCopiesMap_id (t : Option S) :
    tensorCopiesMap (k := k) (X := X) (Y := Y) I (fun _ => LinearMap.id) (fun _ => LinearMap.id) t =
      LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  simp [tensorCopiesMap]

theorem tensorCopiesMap_comp (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y')
    (f' : TreeBasis.BlockHom k X' X'') (g' : TreeBasis.BlockHom k Y' Y'') (t : Option S) :
    tensorCopiesMap I (fun r => (f' r).comp (f r)) (fun r => (g' r).comp (g r)) t =
      (tensorCopiesMap I f' g' t).comp (tensorCopiesMap I f g t) := by
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  change tensorCopiesMap I (fun r => (f' r).comp (f r)) (fun r => (g' r).comp (g r)) t
      (Finsupp.single c 1) =
    tensorCopiesMap I f' g' t (tensorCopiesMap I f g t (Finsupp.single c 1))
  have col (u : TreeBasis.BlockHom k X X') (v : TreeBasis.BlockHom k Y Y') :
      tensorCopiesMap I u v t (Finsupp.single c 1) = fusionVector I c.allowed (u _ (Pi.basisFun k _ c.leftTree)) (v _ (Pi.basisFun k _ c.rightTree)) := by
    rw [tensorCopiesMap, Finsupp.linearCombination_single, one_smul]
  rw [col f g, tensorCopiesMap_fusionVector]
  simp only [tensorCopiesMap, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply]

universe u
variable [Fintype S]

/-- The graded target object with its TY fusion-rule tensor product. -/
noncomputable def familyTensor (X Y : ChannelFamily (Option S) k) : ChannelFamily (Option S) k where
  index := FusionCopies I X.index Y.index

open CategoryTheory

/-- The tensor on morphisms of the category of graded channel families. -/
noncomputable def familyTensorMap {X Y X' Y' : ChannelFamily (Option S) k}
    (f : X ⟶ X') (g : Y ⟶ Y') : familyTensor I X Y ⟶ familyTensor I X' Y' := fun t =>
  (Finsupp.linearEquivFunOnFinite k k _).toLinearMap.comp
    ((tensorCopiesMap I f g t).comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap)

theorem familyTensorMap_id (X Y : ChannelFamily (Option S) k) :
    familyTensorMap I (𝟙 X) (𝟙 Y) = 𝟙 (familyTensor I X Y) := by
  funext t
  ext v i
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I
    (X := X.index) (Y := Y.index) (fun _ => LinearMap.id) (fun _ => LinearMap.id) t
    ((Finsupp.linearEquivFunOnFinite k k _).symm v)) i = v i
  rw [tensorCopiesMap_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

theorem familyTensorMap_comp {X Y X' Y' X'' Y'' : ChannelFamily (Option S) k}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    familyTensorMap I (f ≫ f') (g ≫ g') =
      familyTensorMap I f g ≫ familyTensorMap I f' g' := by
  funext t
  apply LinearMap.ext
  intro v
  let C := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X.index Y.index t)
  let C' := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X'.index Y'.index t)
  let C'' := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X''.index Y''.index t)
  change C'' (tensorCopiesMap I (fun r => (f' r).comp (f r)) (fun r => (g' r).comp (g r)) t (C.symm v)) =
    C'' (tensorCopiesMap I f' g' t (C'.symm (C' (tensorCopiesMap I f g t (C.symm v)))))
  rw [tensorCopiesMap_comp, LinearEquiv.symm_apply_apply]
  rfl

end TYSemigroups.Diagram
