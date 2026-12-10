import TYSemigroups.ErasedSumComparison
import TYSemigroups.TargetMonoidal
import TYSemigroups.InduceJuxtaposition

/-!
# The monoidal equivalence of Theorem 5D.3

The objects of the source are finite sums of reduced diagram words. The tensor
uses concatenation on each pair of summands and the unit is a singleton sum of
the empty list. Evaluation of each diagram entry is the existing path-based
functor. The target uses the §5A associator on each simple channel.
-/

open CategoryTheory
open scoped MonoidalCategory

namespace TYSemigroups.Diagram.ErasedWord

universe u

variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "E" => evaluationEquivalence I χ τ hτ
local notation "U₀" => sumUnit (I := I) (χ := χ) (τ := τ)

/-- Monoidal structure on the additive completion of the actual reduced-word
diagram category, with its previously constructed tensor on matrices. -/
noncomputable def additiveMonoidalCategory : MonoidalCategory (Mat_ (Object D)) := by
  letI := familyMonoidalCategory I χ hτ
  exact juxtapositionMonoidalCategory (E).functor (sumTensorObj D) (sumTensorMap D)
    U₀ (sumUnitIso I χ hτ) (sumComparison I χ hτ) (sumComparison_natural I χ hτ)

/-- The strong monoidal structure of the evaluation functor. -/
noncomputable def additiveEvaluationMonoidal :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    (E).functor.Monoidal := by
  letI := familyMonoidalCategory I χ hτ
  exact juxtapositionFunctorMonoidal (E).functor (sumTensorObj D) (sumTensorMap D)
    U₀ (sumUnitIso I χ hτ) (sumComparison I χ hτ) (sumComparison_natural I χ hτ)

/-- Theorem 5D.3 for monoids. The additive evaluation equivalence carries
strong monoidal structures in both directions, with monoidal unit and counit. -/
theorem monoidalEvaluationEquivalence :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    letI := additiveEvaluationMonoidal I χ hτ
    letI := (E).inverseMonoidal
    (E).IsMonoidal := by
  letI := familyMonoidalCategory I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  letI := (E).inverseMonoidal
  infer_instance

/-- The unit comparison is the one on the empty boundary evaluated as a single
summand. -/
theorem evaluation_unit_map :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    letI := additiveEvaluationMonoidal I χ hτ
    Functor.LaxMonoidal.ε (E).functor = (sumUnitIso I χ hτ).hom := rfl

/-- The tensorator is the finite-sum comparison followed by the explicit
global-unit contractions at the concatenated boundaries. -/
theorem evaluation_tensor_map (M N : Mat_ (Object D)) :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    letI := additiveEvaluationMonoidal I χ hτ
    Functor.LaxMonoidal.μ (E).functor M N = (sumComparison I χ hτ M N).hom := rfl

/-- A proposed diagram associator is uniquely determined by testing its tensor
coherence square under the constructed equivalence. -/
theorem associator_identified (U V W : Mat_ (Object D))
    (a : sumTensorObj D (sumTensorObj D U V) W ⟶ sumTensorObj D U (sumTensorObj D V W))
    (H : familyTensorMap I (sumComparison I χ hτ U V).hom (𝟙 ((E).functor.obj W)) ≫
      (sumComparison I χ hτ (sumTensorObj D U V) W).hom ≫ (E).functor.map a =
      (familyAssociator I χ hτ ((E).functor.obj U) ((E).functor.obj V) ((E).functor.obj W)).hom ≫
      familyTensorMap I (𝟙 ((E).functor.obj U)) (sumComparison I χ hτ V W).hom ≫
      (sumComparison I χ hτ U (sumTensorObj D V W)).hom) :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    (α_ U V W).hom = a := by
  letI := familyMonoidalCategory I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  apply (E).functor.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ (E).functor (U ⊗ V) W)).mp
  apply (cancel_epi (Functor.LaxMonoidal.μ (E).functor U V ▷ (E).functor.obj W)).mp
  exact (Functor.LaxMonoidal.associativity (E).functor U V W).trans H.symm

theorem leftUnitor_identified (U : Mat_ (Object D)) (l : sumTensorObj D U₀ U ⟶ U)
    (H : familyTensorMap I (sumUnitIso I χ hτ).hom (𝟙 ((E).functor.obj U)) ≫
      (sumComparison I χ hτ U₀ U).hom ≫ (E).functor.map l =
      (familyLeftUnitor I ((E).functor.obj U)).hom) :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    (λ_ U).hom = l := by
  letI := familyMonoidalCategory I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  apply (E).functor.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ (E).functor (𝟙_ _) U)).mp
  apply (cancel_epi (Functor.LaxMonoidal.ε (E).functor ▷ (E).functor.obj U)).mp
  exact (Functor.LaxMonoidal.left_unitality (E).functor U).symm.trans H.symm

theorem rightUnitor_identified (U : Mat_ (Object D)) (r : sumTensorObj D U U₀ ⟶ U)
    (H : familyTensorMap I (𝟙 ((E).functor.obj U)) (sumUnitIso I χ hτ).hom ≫
      (sumComparison I χ hτ U U₀).hom ≫ (E).functor.map r =
      (familyRightUnitor I ((E).functor.obj U)).hom) :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    (ρ_ U).hom = r := by
  letI := familyMonoidalCategory I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  apply (E).functor.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ (E).functor U (𝟙_ _))).mp
  apply (cancel_epi ((E).functor.obj U ◁ Functor.LaxMonoidal.ε (E).functor)).mp
  exact (Functor.LaxMonoidal.right_unitality (E).functor U).symm.trans H.symm

end TYSemigroups.Diagram.ErasedWord
