import TYSemigroups.ErasedEvaluationLinear
import TYSemigroups.ErasedMonoidalEquivalence
import Mathlib.CategoryTheory.Monoidal.Linear

/-! The two tensor products in the monoidal equivalence of Theorem 5D.3
are linear in each morphism variable. -/

open CategoryTheory
namespace TYSemigroups.Diagram

universe u
variable {A : Type*} {S : Type u} {k : Type*} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S)
    {X X' Y Y' : ChannelFamily.{u} (Option S) k}

private theorem tensor_column (f : X ⟶ X') (g : Y ⟶ Y') {t : Option S}
    (c : FusionCopies I X.index Y.index t) :
    familyTensorMap I f g t (Pi.basisFun k _ c) =
      Finsupp.linearEquivFunOnFinite k k _ (fusionVector I c.allowed
        (f _ (Pi.basisFun k _ c.leftTree)) (g _ (Pi.basisFun k _ c.rightTree))) := by
  classical
  let ck := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X.index Y.index t)
  have bas : ck.symm (Pi.basisFun k _ c) = Finsupp.single c 1 := by
    apply ck.injective
    ext q
    simp [ck, Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply]
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I f g t
    (ck.symm (Pi.basisFun k _ c))) = _
  simp only [bas, tensorCopiesMap, Finsupp.linearCombination_single, one_smul]

theorem familyTensorMap_smul_left (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    familyTensorMap I (r • f) g = r • familyTensorMap I f g := by
  funext t
  apply (Pi.basisFun k _).ext
  intro c
  change familyTensorMap I (r • f) g t _ = r • familyTensorMap I f g t _
  simp only [tensor_column]
  rw [show ((r • f) c.leftRoot) = r • f c.leftRoot by rfl]
  simp only [LinearMap.smul_apply, map_smul]

theorem familyTensorMap_smul_right (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    familyTensorMap I f (r • g) = r • familyTensorMap I f g := by
  funext t
  apply (Pi.basisFun k _).ext
  intro c
  change familyTensorMap I f (r • g) t _ = r • familyTensorMap I f g t _
  simp only [tensor_column]
  rw [show ((r • g) c.rightRoot) = r • g c.rightRoot by rfl]
  simp only [LinearMap.smul_apply, map_smul]

/-- The tensor of arbitrary graded morphisms in the finite semigroup case,
as a bilinear map, retaining the external fusion vertex. -/
noncomputable def familyTensorBilinear :
    (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (familyTensor I X Y ⟶ familyTensor I X' Y') where
  toFun f := {
    toFun := familyTensorMap I f
    map_add' := fun g h => by
      simpa [Fin.sum_univ_two] using familyTensorMap_sum_right I f ![g,h]
    map_smul' := fun r g => familyTensorMap_smul_right I r f g }
  map_add' f g := by
    ext1 h
    simpa [Fin.sum_univ_two] using familyTensorMap_sum_left I ![f,g] h
  map_smul' r f := by
    ext1 g
    exact familyTensorMap_smul_left I r f g

/-- The juxtaposition of finite matrices of diagrams over a semigroup,
with bilinearity inherited entry by entry from the diagram quotient. -/
noncomputable def sumTensorBilinear {I : GroupIdeal A S} (R : Relations I k)
    (M M' N N' : DiagramSum R) :
    (M ⟶ M') →ₗ[k] (N ⟶ N') →ₗ[k] (sumTensorObj R M N ⟶ sumTensorObj R M' N') where
  toFun f := {
    toFun := sumTensorMap R f
    map_add' := by
      intro g h
      funext i j
      apply map_add
    map_smul' := by
      intro r g
      funext i j
      exact ((tensorQ R) (f i.1 j.1)).map_smul r (g i.2 j.2) }
  map_add' f g := by
    ext1 h
    funext i j
    exact congrArg (fun l => DFunLike.coe l (h i.2 j.2))
      ((tensorQ R).map_add (f i.1 j.1) (g i.1 j.1))
  map_smul' r f := by
    ext1 g
    funext i j
    exact congrArg (fun l => DFunLike.coe l (g i.2 j.2))
      ((tensorQ R).map_smul r (f i.1 j.1))

section Monoid
variable {A : Type*} {S : Type u} {k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S]
    [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

theorem familyMonoidalPreadditive :
    letI := familyMonoidalCategory I χ hτ
    MonoidalPreadditive (ChannelFamily.{u} (Option S) k) := by
  letI := familyMonoidalCategory I χ hτ
  constructor
  · exact fun {_ _ _} => familyTensorMap_zero_right I _
  · exact fun {_ _ _} => familyTensorMap_zero_left I _
  · intro X Y Z f g
    simpa [Fin.sum_univ_two] using familyTensorMap_sum_right I (𝟙 X) ![f,g]
  · intro X Y Z f g
    simpa [Fin.sum_univ_two] using familyTensorMap_sum_left I ![f,g] (𝟙 X)

theorem familyMonoidalLinear :
    letI := familyMonoidalCategory I χ hτ
    letI := familyMonoidalPreadditive I χ hτ
    MonoidalLinear k (ChannelFamily.{u} (Option S) k) := by
  letI := familyMonoidalCategory I χ hτ
  letI := familyMonoidalPreadditive I χ hτ
  exact ⟨fun X _ _ r f => familyTensorMap_smul_right I r (𝟙 X) f,
    fun r _ _ f X => familyTensorMap_smul_left I r f (𝟙 X)⟩

namespace ErasedWord
local notation "E" => evaluationEquivalence I χ τ hτ

instance evaluationEquivalence_additive : (E).functor.Additive := by
  letI : (sumToPositive (I := I) (χ := χ) (τ := τ)).Additive := ⟨rfl⟩
  change ((sumToPositive (I := I) (χ := χ) (τ := τ)) ⋙ additiveEvaluation I χ τ hτ).Additive
  infer_instance

theorem additiveMonoidalPreadditive :
    letI := additiveMonoidalCategory I χ hτ
    MonoidalPreadditive (Mat_ (Object D)) := by
  letI := familyMonoidalCategory I χ hτ
  letI := familyMonoidalPreadditive I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  exact monoidalPreadditive_of_faithful (E).functor

theorem additiveMonoidalLinear :
    letI := additiveMonoidalCategory I χ hτ
    letI := additiveMonoidalPreadditive I χ hτ
    MonoidalLinear k (Mat_ (Object D)) := by
  letI := familyMonoidalCategory I χ hτ
  letI := familyMonoidalPreadditive I χ hτ
  letI := familyMonoidalLinear I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveMonoidalPreadditive I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  exact monoidalLinearOfFaithful k (E).functor

end ErasedWord
end Monoid
end TYSemigroups.Diagram
