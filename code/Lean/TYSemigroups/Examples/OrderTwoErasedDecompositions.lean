import TYSemigroups.ErasedFixedCombDecomposition
import TYSemigroups.Examples.OrderTwoPowerDecompositions

/-! Example 6E.4 in the reduced monoid diagram category. In degree four
the first two copies are empty boundaries precisely when the ideal unit
equals the global unit. -/

open CategoryTheory CategoryTheory.Limits

namespace TYSemigroups.Diagram.OrderTwoDecompositions

noncomputable section
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) {χ : TYBicharacter A k} (T : OrderTwoData χ) (τ : k)
local notation "D" => globalRelations I χ τ
local notation "L" => Mat_.embedding (ErasedWord.Object D)

/-- The reduced red cube is the sum of two red strands. -/
def reducedThreeRedIso :
    (L).obj ⟨ErasedWord.redPower S 3⟩ ≅ ErasedWord.combRootSum D (fun _ : Fin 2 => none) :=
  ErasedWord.redPowerRootIso 3 (by decide) _ (threeRedIso T D)

/-- The two copies of the ideal identity precede the two copies of `g`. -/
def reducedFourRedIso :
    (L).obj ⟨ErasedWord.redPower S 4⟩ ≅
      ErasedWord.combRootSum D (fun i : Fin 4 => some (I.incl (![1, 1, T.g, T.g] i))) := by
  rw [← fourRedIso_roots T]
  exact ErasedWord.redPowerRootIso 4 (by decide) _ (fourRedIso T D)

/-- The reduced red fifth power is the sum of four red strands. -/
def reducedFiveRedIso :
    (L).obj ⟨ErasedWord.redPower S 5⟩ ≅ ErasedWord.combRootSum D (fun _ : Fin 4 => none) :=
  ErasedWord.redPowerRootIso 5 (by decide) _ (fiveRedIso T D)

/-- All three reduced-word isomorphisms with the selected finite biproducts. -/
def example6E4_reduced_biproducts :
    ((L).obj ⟨ErasedWord.redPower S 3⟩ ≅ ⨁ fun _ : Fin 2 => (L).obj ⟨ErasedWord.strand none⟩) ×
    ((L).obj ⟨ErasedWord.redPower S 4⟩ ≅ ⨁ fun i : Fin 4 =>
      (L).obj ⟨ErasedWord.strand (some (I.incl (![1, 1, T.g, T.g] i)))⟩) ×
    ((L).obj ⟨ErasedWord.redPower S 5⟩ ≅ ⨁ fun _ : Fin 4 => (L).obj ⟨ErasedWord.strand none⟩) :=
  ⟨reducedThreeRedIso I T τ ≪≫ (ErasedWord.combRootSum D (fun _ : Fin 2 => none)).isoBiproductEmbedding,
    reducedFourRedIso I T τ ≪≫ (ErasedWord.combRootSum D
      (fun i : Fin 4 => some (I.incl (![1, 1, T.g, T.g] i)))).isoBiproductEmbedding,
    reducedFiveRedIso I T τ ≪≫ (ErasedWord.combRootSum D (fun _ : Fin 4 => none)).isoBiproductEmbedding⟩

omit [Fintype S] in
/-- Exactly the first two summands can be empty boundaries, and only when
the two identities coincide. -/
theorem fourRed_empty_summand_iff (i : Fin 4) :
    ((ErasedWord.combRootSum D
      (fun j : Fin 4 => some (I.incl (![1, 1, T.g, T.g] j)))).X i).word = [] ↔
      I.localUnit = 1 ∧ i.val < 2 := by
  have hg : I.incl T.g ≠ 1 := by
    intro h
    exact T.ne_one <| (I.retraction_incl T.g).symm.trans
      ((congrArg I.retraction h).trans I.retraction_one)
  fin_cases i <;> simp [ErasedWord.combRootSum, ErasedWord.strand, GroupIdeal.localUnit, hg]

end
end TYSemigroups.Diagram.OrderTwoDecompositions
