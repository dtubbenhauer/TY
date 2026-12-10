import TYSemigroups.ErasedEvaluation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TYSemigroups.MixedEmptyBoundary
import TYSemigroups.RedLocalSnakes

/-! The proper ideal of the two-element monoid distinguishes a local red loop
from a cup or cap with empty ambient boundary. -/

namespace TYSemigroups.Diagram.Example5E4

open scoped AdjoinedUnit
open ThreeRedTrees

variable {k : Type*} [Field k] (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations groupIdeal χ τ
include hτ

/-- Every morphism in either direction between the empty boundary and two
red strands is zero, for any normalized datum over the ground field. -/
theorem empty_twoRed_vanish :
    Subsingleton (ErasedWord.Hom D ([] : ErasedWord S) mm) ∧
    Subsingleton (ErasedWord.Hom D mm ([] : ErasedWord S)) := by
  classical
  have proper : ¬ Function.Surjective groupIdeal.incl := by
    intro h
    obtain ⟨a, ha⟩ := h 1
    exact WithOne.coe_ne_one ha
  have dims := ErasedWord.finrank_empty_mixed_of_proper groupIdeal χ τ hτ proper mm (by decide)
  letI := CombFamily.finiteIndex (fixedComb D)
  letI := Module.Finite.of_basis (ErasedWord.treeBasis groupIdeal χ τ hτ [] mm)
  letI := Module.Finite.of_basis (ErasedWord.treeBasis groupIdeal χ τ hτ mm [])
  exact ⟨Module.finrank_zero_iff.mp dims.1, Module.finrank_zero_iff.mp dims.2⟩

/-- The two local snake identities in the same two-element example. Their
outside black boundary is `e`, the image of the ideal identity. -/
theorem local_red_snakes :
    compQ D (IL D 1) (τ⁻¹ • PR D 1) = ofRaw D (.id red) ∧
    compQ D (IR D 1) (τ⁻¹ • PL D 1) = ofRaw D (.id red) := by
  have h₁ := RedDuality.left_right_snake groupIdeal χ hτ e rfl
  have h₂ := RedDuality.right_left_snake groupIdeal χ hτ e rfl
  simp only [RedDuality.cap, map_smul, LinearMap.smul_apply, tensorQ_ofRaw, compQ_ofRaw] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

end TYSemigroups.Diagram.Example5E4
