import TYSemigroups.BraidingCounts
import TYSemigroups.MonoidalBraidings

/-! Existence and counts on the actual monoid category with the empty word. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object D)
attribute [local instance] reducedMonoidal

/-- Passing between positive representatives and the empty-word construction
classifies the same braidings on all finite sums. -/
noncomputable def reducedPositiveEquiv :
    BraidedCategory C ≃ (additiveSemigroupal D).Braiding :=
  Semigroupal.braidingMonoidalEquiv.symm.trans <|
    (reducedFamilyEquiv I χ (τ := τ)).braidingEquiv.symm.trans
      (treeBasisSemigroupalEquivalence I χ H).braidingEquiv

theorem reduced_algebraicallyClosed_existence [IsAlgClosed k] :
    Nonempty (BraidedCategory C) ↔ (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) :=
  (reducedPositiveEquiv I χ (τ := τ)).nonempty_congr.trans (algebraicallyClosed_existence I χ H)

theorem card_reducedBraidings [IsAlgClosed k] (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    Nat.card (BraidedCategory C) = Fintype.card A * (if ringChar k=2 then 1 else 2) :=
  (Nat.card_congr (reducedPositiveEquiv I χ (τ := τ))).trans (card_diagramBraidings I χ H hc ha)

end TYSemigroups.Diagram.Braiding
