import TYSemigroups.ThreeRedAssociatorExtraction
import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Multiplicity-free coordinates of the given categorical associator
Use a zero projection and inclusion for an absent channel. Resolution of the
identity at each binary vertex and Schur's lemma suffice to compute the
three-object fusion change on every channel. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.ChannelAssociator
noncomputable section
variable {L C k : Type*} [Fintype L] [Field k] [IsAlgClosed k] [Category C]
    [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [MonoidalPreadditive C]
    (X : L → C) [∀ i, Simple (X i)] [∀ i, FiniteDimensional k (X i ⟶ X i)]
    (p : ∀ a b t, X a ⊗ X b ⟶ X t) (i : ∀ a b t, X t ⟶ X a ⊗ X b)

def fusionLeft (a b c t e : L) := (p a b e ▷ X c) ≫ p e c t
def splittingLeft (a b c t e : L) := i e c t ≫ (i a b e ▷ X c)
def fusionRight (a b c t j : L) := (X a ◁ p b c j) ≫ p a j t

/-- The original associator between the actual splitting and fusion trees.
The last two arguments are the source column, then the target row. -/
def entry (a b c t e j : L) : k :=
  (endomorphism_simple_eq_smul_id k
    (splittingLeft X i a b c t e ≫ (α_ (X a) (X b) (X c)).hom ≫ fusionRight X p a b c t j)).choose

omit [Fintype L] [MonoidalPreadditive C] in
theorem entry_eq (a b c t e j : L) :
    entry X p i a b c t e j (k:=k) • 𝟙 (X t) =
      splittingLeft X i a b c t e ≫ (α_ (X a) (X b) (X c)).hom ≫ fusionRight X p a b c t j :=
  (endomorphism_simple_eq_smul_id k _).choose_spec

variable (resolve : ∀ a b, ∑ t, p a b t ≫ i a b t = 𝟙 (X a ⊗ X b))

omit [HasKernels C] [∀ i, Simple (X i)] in
include resolve in
theorem left_complete (a b c : L) :
    ∑ e, ∑ t, fusionLeft X p a b c t e ≫ splittingLeft X i a b c t e = 𝟙 _ := by
  calc
    _ = ∑ e, (p a b e ▷ X c) ≫ (∑ t, p e c t ≫ i e c t) ≫ (i a b e ▷ X c) := by
      simp [fusionLeft, splittingLeft, Preadditive.comp_sum, Preadditive.sum_comp]
    _ = _ := by
      simp_rw [resolve,Category.id_comp, ← MonoidalCategory.comp_whiskerRight]
      rw [← sum_whiskerRight, resolve, MonoidalCategory.id_whiskerRight]

variable (separates : ∀ {a b}, (X a ≅ X b) → a = b)

include resolve separates in
theorem fusion_change (a b c t j : L) :
    (α_ (X a) (X b) (X c)).hom ≫ (X a ◁ p b c j) ≫ p a j t =
      ∑ e, entry (k:=k) X p i a b c t e j • ((p a b e ▷ X c) ≫ p e c t) := by
  classical
  let g := (α_ (X a) (X b) (X c)).hom ≫ fusionRight X p a b c t j
  change g = ∑ e, _ • fusionLeft X p a b c t e
  calc
    g = (∑ e, ∑ v, fusionLeft X p a b c v e ≫ splittingLeft X i a b c v e) ≫ g := by
      rw [left_complete X p i resolve, Category.id_comp]
    _ = _ := by
      rw [Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro e _
      rw [Preadditive.sum_comp, Finset.sum_eq_single t]
      · rw [Category.assoc]
        change fusionLeft X p a b c t e ≫ (splittingLeft X i a b c t e ≫ _ ≫ _) = _
        rw [← entry_eq (k:=k) X p i]
        simp
      · intro v _ hvt
        rw [Category.assoc]
        have h0 : splittingLeft X i a b c v e ≫ g = 0 := by
          by_contra h
          letI := (isIso_iff_nonzero _).mpr h
          exact hvt (separates (asIso (splittingLeft X i a b c v e ≫ g)))
        rw [h0,comp_zero]
      · simp
end
end TYSemigroups.ChannelAssociator
