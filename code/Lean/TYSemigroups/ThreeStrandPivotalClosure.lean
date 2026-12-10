import TYSemigroups.DiagramPivotalClosure
import TYSemigroups.RightPartialClosure
import TYSemigroups.PositiveMonoidal
import TYSemigroups.WholeGroupIdeal
import TYSemigroups.MixedHomDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The full local closure on three red strands is an iterated partial closure.
Sliding the outer legs of a tree pair through the first bend leaves a black
morphism from its source channel to its target channel. -/
namespace TYSemigroups.Diagram.PivotalClosure

open CategoryTheory MonoidalCategory ThreeRedTrees

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "hτ" => hn.out

local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "m" => ErasedWord.pos D red
local notation "mm" => ErasedWord.pos D pair
local notation "cup" => RedDuality.cup J χ (τ := τ) 1 rfl
local notation "cap" => RedDuality.cap J χ (τ := τ) 1 rfl
private abbrev blackObj (a : A) := ErasedWord.pos D (Word.one (some a))
local notation "B(" a ")" => blackObj χ (τ := τ) a

noncomputable local instance threeStrandPivotalClosureMonoidalCategory : MonoidalCategory (Diagram.Object D) := ErasedWord.positiveMonoidal J χ hτ

/-- First bend of the complete three-strand closure in the local category. -/
noncomputable def partialTriple (ρ : k) (f : Hom D triple triple) : Hom D pair pair :=
  PivotalTrace.partialClosure (M := m) (N := m) (X := mm) (Y := mm) cup (ρ • cap) f

/-- Close the three strands from the right. -/
noncomputable def closeTriple (ρ : k) (f : Hom D triple triple) :
    Hom D (.one (some (1 : A))) (.one (some 1)) :=
  closePair J χ ρ (partialTriple χ (τ := τ) ρ f)

include hn in
private theorem black_vanish (a c : A) (h : c ≠ a) :
    Subsingleton (Hom D (.one (some c)) (.one (some a))) := by
  classical
  letI := CombFamily.finiteIndex (fixedComb D)
  letI := Module.Finite.of_basis (fixedTreeBasis J χ τ hτ (.one (some c)) (.one (some a)))
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [mixedWord_finrank J χ τ hτ]
  simp [mixedHomDimension, Word.redCount, Word.blackProduct, Word.one, h]

private abbrev br (a : A) : outputs J (some a) none :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

private theorem pulled_back (ρ : k) (a c : A) (h : c ≠ a) :
    partialTriple χ (τ := τ) ρ (matrixUnit J χ c a) = 0 := by
  let P : mm ⟶ B(a) := ofRaw D (.proj _ _ (redChannels a))
  let I : B(c) ⟶ mm := ofRaw D (.incl _ _ (redChannels c))
  let mid : B(a) ⊗ m ⟶ B(c) ⊗ m :=
    ofRaw D (.proj _ _ (br a)) ≫ ofRaw D (.incl _ _ (br c))
  have hfac : matrixUnit J χ (τ := τ) c a = P ▷ m ≫ mid ≫ I ▷ m := by
    change compQ D (PL D a) (IL D c) = _
    unfold PL IL leftFusion
    simp only [P, I, mid, ← compQ_ofRaw, ← tensorQ_ofRaw]
    change compQ D (compQ D _ _) (compQ D _ _) = compQ D _ (compQ D (compQ D _ _) _)
    simp only [compQ_assoc]
    rfl
  rw [hfac, partialTriple, PivotalTrace.partial_outer]
  have z := (black_vanish χ (τ := τ) c a (Ne.symm h)).elim
    (PivotalTrace.partialClosure (M := m) (N := m) (X := B(a)) (Y := B(c)) cup (ρ • cap) mid) 0
  rw [z]
  simp

private theorem partial_diag (ρ : k) (a : A) :
    partialTriple χ (τ := τ) ρ (matrixUnit J χ a a) = (ρ * τ⁻¹) • binaryProjector D a := by
  unfold partialTriple matrixUnit
  rw [left_pair_projector]
  change PivotalTrace.partialClosure (M := m) (N := m) cup (ρ • cap)
    ((binaryProjector D a : mm ⟶ mm) ▷ m) = _
  rw [PivotalTrace.partial_whisker]
  have hloop : (cup : 𝟙_ (Diagram.Object D) ⟶ m ⊗ m) ≫ (ρ • cap) =
      (ρ * τ⁻¹) • 𝟙 (𝟙_ (Diagram.Object D)) := by
    change compQ D cup (ρ • cap) = _
    rw [map_smul, RedDuality.loop, smul_smul]
    rfl
  rw [hloop]
  have hwl : mm ◁ ((ρ * τ⁻¹) • 𝟙 (𝟙_ (Diagram.Object D))) =
      (ρ * τ⁻¹) • 𝟙 (mm ⊗ 𝟙_ (Diagram.Object D)) := by
    change tensorQ D _ ((ρ * τ⁻¹) • _) = _
    rw [map_smul]
    exact congrArg ((ρ * τ⁻¹) • ·) (MonoidalCategory.whiskerLeft_id mm _)
  erw [hwl]
  change (binaryProjector D a : mm ⟶ mm) ≫ (ρ_ mm).inv ≫ ((ρ * τ⁻¹) • 𝟙 _) ≫ (ρ_ mm).hom = _
  simp

open scoped Classical in
/-- Lemma 7F.1 for the actual three-red tree matrix units. The off-diagonal
terms vanish at the first bend. Each remaining diagonal term closes to d_m. -/
theorem closeTriple_matrixUnit (ρ : k) (hρ : ρ ^ 2 = 1) (a c : A) :
    closeTriple χ (τ := τ) ρ (matrixUnit J χ a c) =
      if a = c then (ρ * τ⁻¹) • ofRaw D (.id (.one (some (1 : A)))) else 0 := by
  unfold closeTriple
  by_cases h : a = c
  · subst c
    rw [if_pos rfl, partial_diag]
    have lin (s : k) (f : Hom D pair pair) : closePair J χ ρ (s • f) = s • closePair J χ ρ f := by
      simp only [closePair, partialPair, map_smul, LinearMap.smul_apply, closeRed_smul]
      exact smul_comm _ _ _
    rw [lin, closePair_binaryProjector J χ hτ ρ hρ]
    rfl
  · rw [if_neg h, pulled_back χ (τ := τ) ρ _ _ h]
    simp [closePair, partialPair, closeRed]

end TYSemigroups.Diagram.PivotalClosure
