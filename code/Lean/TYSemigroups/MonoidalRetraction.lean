import TYSemigroups.ReducedRetraction
import TYSemigroups.SemigroupalUnit

/-! Proposition 5A.2, monoid case. Tensor-preserving relabelling on reduced
additive diagrams is strong monoidal. Its unit comparison is normalized by
the action of the empty boundary, using the given tensorator. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.IdealRelabelling
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Monoid S] [Fintype A]
    [Fintype S] [Field k] (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1) (I : GroupIdeal A S)
local notation "J" => GroupIdeal.whole A
local notation "Dₗ" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "Cₗ" => Mat_ (ErasedWord.Object Dₗ)
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "F" => reducedRetraction χ H I
local notation "M" => reducedRetractionComparison χ H I

/-- Monoid case of Proposition 5A.2 on finite sums of actual reduced words. -/
noncomputable def reducedRetractionMonoidal :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    letI := ErasedWord.additiveMonoidalCategory J χ H
    (F).Monoidal := by
  letI := ErasedWord.additiveMonoidalCategory I χ H
  letI := ErasedWord.additiveMonoidalCategory J χ H
  exact ((M).withUnit (reducedRetractionUnit χ H I)).toMonoidal

/-- The tensor comparison is the one induced by relabelling fusion diagrams. -/
theorem reducedRetraction_tensor (X Y : C) :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := reducedRetractionMonoidal χ H I
    Functor.LaxMonoidal.μ (F) X Y = ((M).μ X Y).hom := rfl

/-- The map on tensor units is uniquely determined by the given diagram
tensorator. This test involves only the actual empty-word object. -/
theorem reducedRetraction_unit_unique :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := reducedRetractionMonoidal χ H I
    ∀ a : 𝟙_ Cₗ ⟶ (F).obj (𝟙_ C),
      a ▷ (F).obj (𝟙_ C) ≫ ((M).μ (𝟙_ C) (𝟙_ C)).hom ≫ (F).map (λ_ (𝟙_ C)).hom =
          (λ_ ((F).obj (𝟙_ C))).hom →
      a = Functor.LaxMonoidal.ε (F) := by
  letI := ErasedWord.additiveMonoidalCategory I χ H
  letI := ErasedWord.additiveMonoidalCategory J χ H
  letI := reducedRetractionMonoidal χ H I
  exact (M).unit_unique (reducedRetractionUnit χ H I)

end TYSemigroups.Diagram.IdealRelabelling
