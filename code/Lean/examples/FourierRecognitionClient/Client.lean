import TYSemigroups.TYClassification
import TYSemigroups.TYParameterRealizations
import R13Targets
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.PUnit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Applications of the reconstruction and equivalence criterion in Theorem 4E.10. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TYSemigroups
open TYSemigroups.TYChannels
namespace FourierRecognitionClient

universe c d u w v

variable {A : Type u} {B : Type w} {k : Type v}
    [CommGroup A] [Fintype A] [CommGroup B] [Fintype B] [Field k] [IsAlgClosed k]

/-- These are the exact two open targets from the preceding release. -/
theorem r13_realizeFourierModel (M : Realization.{c,d} A k) :
    OpenTargets.realizeFourierModel M :=
  Realization.realizeFourierModel M

theorem r13_classifyData (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (h : (Fintype.card A : k) * τ ^ 2 = 1) (h' : (Fintype.card B : k) * τ' ^ 2 = 1) :
    OpenTargets.classifyData χ χ' τ τ' h h' :=
  Realization.classifyData χ χ' τ τ' h h'

/-- For an arbitrary realization, extract parameters and the monoidal structure on the
specified functor taking its strands to the corresponding diagram strands. -/
theorem reconstruct (M : Realization.{c,d} A k) :
    ∃ (χ : TYBicharacter A k) (τ : k) (h : (Fintype.card A : k) * τ ^ 2 = 1),
      Nonempty (M.additiveEquivalence (Realization.diagram χ τ h)).functor.CoreMonoidal := by
  obtain ⟨_, _, _, _, χ, τ, h, _, _, monoidal⟩ := Realization.realizeFourierModel M
  exact ⟨χ, τ, h, monoidal⟩

/-- Equivalence of the actual additive diagram categories as linear monoidal categories. -/
abbrev EquivalentModels (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (h : (Fintype.card A : k) * τ ^ 2 = 1) (h' : (Fintype.card B : k) * τ' ^ 2 = 1) : Prop :=
  ∃ E : (Realization.diagram χ τ h).C ≌ (Realization.diagram χ' τ' h').C,
    E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal

variable (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (h : (Fintype.card A : k) * τ ^ 2 = 1) (h' : (Fintype.card B : k) * τ' ^ 2 = 1)

/-- Extract the isometry and the Fourier normalization from any equivalence. -/
theorem parameters_of_equivalence (E : EquivalentModels χ χ' τ τ' h h') :
    ∃ f : A ≃* B, (∀ a b, χ'.value (f a) (f b) = χ.value a b) ∧ τ' = τ :=
  (Realization.classifyData χ χ' τ τ' h h').mp E

/-- Construct an equivalence from the isometry, including changes of label type. -/
theorem equivalence_of_parameters (f : A ≃* B)
    (hf : ∀ a b, χ'.value (f a) (f b) = χ.value a b) (ht : τ' = τ) :
    EquivalentModels χ χ' τ τ' h h' :=
  (Realization.classifyData χ χ' τ τ' h h').mpr ⟨f, hf, ht⟩

/-- For the one-channel model the sign of the Fourier scalar is the full invariant,
also in characteristic two. -/
theorem one_channel (χ₁ χ₂ : TYBicharacter PUnit.{1} k) (t₁ t₂ : k)
    (h₁ : (Fintype.card PUnit.{1} : k) * t₁ ^ 2 = 1)
    (h₂ : (Fintype.card PUnit.{1} : k) * t₂ ^ 2 = 1) :
    EquivalentModels χ₁ χ₂ t₁ t₂ h₁ h₂ ↔ t₂ = t₁ := by
  constructor
  · intro h
    obtain ⟨_, _, ht⟩ := parameters_of_equivalence χ₁ χ₂ t₁ t₂ h₁ h₂ h
    exact ht
  · intro ht
    apply equivalence_of_parameters χ₁ χ₂ t₁ t₂ h₁ h₂ (MulEquiv.refl _) _ ht
    intro a b
    rw [Subsingleton.elim a 1]
    change χ₂.value 1 b = χ₁.value 1 b
    rw [χ₂.value_one_left, χ₁.value_one_left]

/-- The unique bicharacter on the trivial black group. -/
def trivialPairing (K : Type*) [Field K] : TYBicharacter PUnit.{1} K where
  pairing := 1
  symmetric _ _ := rfl
  nondegenerate _ ha := (ha (Subsingleton.elim _ _)).elim

/-- The two one-channel categories over the complex numbers are inequivalent. -/
theorem opposite_normalizations :
    ¬ EquivalentModels (trivialPairing ℂ) (trivialPairing ℂ) 1 (-1)
      (by simp) (by simp) := by
  intro E
  have he := (one_channel (trivialPairing ℂ) (trivialPairing ℂ) 1 (-1)
    (by simp) (by simp)).mp E
  norm_num at he

/-- In characteristic two every allowable one-channel normalization gives the same
linear monoidal equivalence class. -/
theorem characteristic_two [CharP k 2] (χ₁ χ₂ : TYBicharacter PUnit.{1} k)
    (t₁ t₂ : k) (h₁ : (Fintype.card PUnit.{1} : k) * t₁ ^ 2 = 1)
    (h₂ : (Fintype.card PUnit.{1} : k) * t₂ ^ 2 = 1) :
    EquivalentModels χ₁ χ₂ t₁ t₂ h₁ h₂ := by
  apply (one_channel χ₁ χ₂ t₁ t₂ h₁ h₂).mpr
  have unique (x : k) (hx : (Fintype.card PUnit.{1} : k) * x ^ 2 = 1) : x = 1 := by
    have e : x * x = 1 := by simpa [sq] using hx
    rcases mul_self_eq_one_iff.mp e with h | h
    · exact h
    · simpa only [CharTwo.neg_eq] using h
  exact (unique t₂ h₂).trans (unique t₁ h₁).symm

/-- A different intrinsic unit-channel contraction obstructs a linear monoidal
equivalence between any two realizations, even when no normal basis is specified. -/
theorem unit_channel_obstruction {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (M : Realization G k) (N : Realization H k) (hτ : N.unitValue ≠ M.unitValue) :
    ¬ ∃ E : M.C ≌ N.C, E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal := by
  intro E
  obtain ⟨_, _, ht⟩ := (Realization.classifyRealizations M N).mp E
  exact hτ ht

end FourierRecognitionClient
