import TYSemigroups.BlackSimpleRealization
import TYSemigroups.BlackGaugeCohomology
import TYSemigroups.SemigroupalBiproductEmbedding

/-! # Recognition of an arbitrary semisimple black category (§2G)
Given simple representatives and binary multiplication isomorphisms, the whole
semisimple category is strongly equivalent to the graded model of its actual
associator. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
open Semigroupal BlackGraded
noncomputable section
variable {S k C : Type*} [Semigroup S] [Field k] [IsAlgClosed k]
  [Category C] [Preadditive C] [Linear k C] [HasKernels C] [HasFiniteBiproducts C]
  (P : Semigroupal C) (X : S → C) [∀ a, Simple (X a)]
  [∀ a, FiniteDimensional k (X a ⟶ X a)]
  (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) (lin : TensorScalars P k)
  (add : P.Biadditive)

/-- The class of the associator on these representatives. -/
def associatorClass : BlackCocycle.H3 S kˣ :=
  BlackCocycle.classOf S kˣ ⟨coefficient P X v, coefficient_isCocycle P X v lin⟩

omit [HasFiniteBiproducts C] in
theorem associatorClass_independent (v' : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) :
    associatorClass P X v lin = associatorClass P X v' lin := by
  obtain ⟨z, _, hz⟩ := exists_change P X v lin v'
  exact (BlackCocycle.classOf_eq_iff _ _).mpr ⟨z,hz⟩

private abbrev embeddingE := Semigroupal.embeddingEquivalence P add

def realization : BlackGraded.Space S k ⥤ C :=
  Semigroupal.entryFunctor (lineFunctor X) ⋙ (embeddingE P add).underlying.inverse

private instance embeddingLinear : (Mat_.embedding C).Linear k where
  map_smul _ _ := rfl

instance realizationAdditive : (realization (k := k) P X add).Additive := by
  let E := (embeddingE P add).underlying
  letI : E.functor.Additive := inferInstanceAs (Mat_.embedding C).Additive
  exact inferInstanceAs (Semigroupal.entryFunctor (lineFunctor (k := k) X) ⋙ E.inverse).Additive

instance realizationLinear : (realization (k := k) P X add).Linear k := by
  let E := (embeddingE P add).underlying
  letI : E.functor.Additive := inferInstanceAs (Mat_.embedding C).Additive
  letI : E.functor.Linear k := inferInstanceAs ((Mat_.embedding C).Linear k)
  exact inferInstanceAs ((Semigroupal.entryFunctor (lineFunctor X) ⋙ E.inverse).Linear k)

variable (labels : ∀ {a b}, (X a ≅ X b) → a = b)
variable (decomposes : ∀ Y : C, ∃ (n : ℕ) (f : Fin n → S), Nonempty ((⨁ fun i => X (f i)) ≅ Y))

omit [Semigroup S] in
include labels decomposes in
theorem realization_isEquivalence : (realization (k := k) P X add).IsEquivalence := by
  let F := Semigroupal.entryFunctor (lineFunctor (k := k) X)
  let E := (embeddingE P add).underlying
  letI : (lineFunctor (k := k) X).Full := lineFunctor_full X labels
  letI : F.Full := inferInstanceAs (Semigroupal.entryFunctor (lineFunctor X)).Full
  letI : F.Faithful := inferInstanceAs (Semigroupal.entryFunctor (lineFunctor X)).Faithful
  letI : (F ⋙ E.inverse).EssSurj := by
    constructor
    intro Y
    obtain ⟨n,f,⟨iso⟩⟩ := decomposes Y
    let M : BlackGraded.Space S k := ⟨Fin n, fun i => ⟨f i⟩⟩
    refine ⟨M, ⟨E.inverse.mapIso (Semigroupal.singletonBiproduct (F.obj M)) ≪≫ ?_ ≪≫ iso⟩⟩
    exact (E.unitIso.app (⨁ fun i => X (f i))).symm
  change (F ⋙ E.inverse).IsEquivalence
  exact {}

/-- The §2G.2 strong equivalence has no tensor-unit hypothesis. -/
def semisimpleEquivalence :
    (BlackGraded.semigroupal _ (coefficient_isCocycle P X v lin)).Equivalence P := by
  letI := realization_isEquivalence (k := k) P X add labels decomposes
  refine ⟨(realization P X add).asEquivalence, ?_⟩
  exact ((lineComparison X P v lin).onSums (Line.tensor_biadditive _ _) add).comp
    (embeddingE P add).inverseComparison
end
end TYSemigroups.BlackAssociator
