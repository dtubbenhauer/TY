import TYSemigroups.ErasedSumTensor
import TYSemigroups.DirectSumComparison
import TYSemigroups.WordUnitComparison

/-! Tensor and unit comparisons of evaluation on reduced diagram sums.
The monoidal unit in the source is the singleton sum of the empty list. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

universe u
variable {A : Type*} {S : Type u} {k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "Φ" => sumToPositive (I := I) (χ := χ) (τ := τ)
local notation "E" => Diagram.additiveEvaluation I χ τ hτ
local notation "F" => Equivalence.functor (evaluationEquivalence I χ τ hτ)

/-- Evaluation on a pair of sums first uses the positive comparison, then
contracts the unit vertices required by the erased concatenation. -/
noncomputable def sumComparison (M N : Mat_ (Object D)) :
    familyTensor I ((F).obj M) ((F).obj N) ≅ (F).obj (sumTensorObj D M N) :=
  sumTensorComparison I χ hτ ((Φ).obj M) ((Φ).obj N) ≪≫
    (E).mapIso (sumAppendContract I χ τ M N)

theorem sumComparison_natural {M N M' N' : Mat_ (Object D)} (f : M ⟶ M') (g : N ⟶ N') :
    (sumComparison I χ hτ M N).hom ≫ (F).map (sumTensorMap D f g) =
      familyTensorMap I ((F).map f) ((F).map g) ≫ (sumComparison I χ hτ M' N').hom := by
  change ((sumTensorComparison I χ hτ _ _).hom ≫ (E).map (sumAppendContract I χ τ M N).hom) ≫
      (E).map ((Φ).map (sumTensorMap D f g)) = _ ≫ (sumTensorComparison I χ hτ _ _).hom ≫ _
  rw [Category.assoc, ← Functor.map_comp, sumAppendContract_natural, Functor.map_comp,
    ← Category.assoc, sumTensorComparison_natural, Category.assoc]
  rfl

/-- The object is the singleton formal sum containing the empty boundary word. -/
def sumUnit : Mat_ (Object D) := (Mat_.embedding _).obj ⟨[]⟩

noncomputable def sumUnitIso : familyUnit.{u,0} S k ≅ (F).obj (sumUnit (I := I) (χ := χ) (τ := τ)) :=
  fixedUnitIso I χ hτ ≪≫ ((additiveEvaluation_embedding I χ τ hτ).app
    (Diagram.Object.mk (R := D) (.one (some 1)))).symm

end TYSemigroups.Diagram.ErasedWord
