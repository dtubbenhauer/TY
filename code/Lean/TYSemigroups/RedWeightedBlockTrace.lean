import TYSemigroups.RedTreeUnitClosure
import TYSemigroups.RedCellProjectors
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace from the matrices of actual tree pairs

For a red power this computes the existing local diagram closure on any input,
including when the ambient semigroup has a proper group ideal. -/
open CategoryTheory
namespace TYSemigroups.Diagram.RedPowerTrace
open RedSites RedPath IdealRelabelling
open scoped Classical
noncomputable section
attribute [local instance] CombFamily.finiteIndex
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ
local notation "H" => hτ.out
local notation "E" => RedBlocks.allBlocks I χ τ H

/-- Compute the scalar after retraction to the local category. It is the sum
of ordinary matrix traces, weighted by the pivotal dimensions of the roots. -/
theorem scalar_eq_weighted_trace (ρ : Pivotal.Sign k) (W : Word S) (f : End (Object.mk (R := D) W)) :
    scalar I χ ρ W f = ∑ t : Option S,
      (if t.isNone then Pivotal.redDimension ρ τ else 1) * Matrix.trace (E W f t) := by
  classical
  let w (t : Option S) : k := if t.isNone then Pivotal.redDimension ρ τ else 1
  let L : End (Object.mk (R := D) W) →ₗ[k] k :=
    ∑ t : Option S, w t • (Matrix.traceLinearMap _ k k).comp
      ((LinearMap.proj t).comp (E W).toLinearMap)
  have eval (g : End (Object.mk (R := D) W)) : L g = ∑ t, w t * Matrix.trace (E W g t) := by
    simp [L, Matrix.traceLinearMap, smul_eq_mul]
  suffices e : scalar I χ ρ W = L from (LinearMap.congr_fun e f).trans (eval f)
  apply (fixedTreeBasis I χ τ H W W).ext
  rintro ⟨t, b, a⟩
  change scalar I χ ρ W ((fixedTreeBasis I χ τ H W W) _) = _
  rw [fixedTreeBasis_apply]
  change scalar I χ ρ W (RedCells.matrixUnit I χ τ W t a b) = L (RedCells.matrixUnit I χ τ W t a b)
  rw [scalar_matrixUnit, eval, RedCells.allBlocks_matrixUnit, Finset.sum_eq_single t]
  · rw [Pi.single_eq_same]
    by_cases h : a = b
    · subst b
      simp [Matrix.StdBasisMatrix.trace_eq, w]
    · simp [h, Matrix.StdBasisMatrix.trace_zero _ _ _ (Ne.symm h)]
  · intro s _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- In each even power the scalar of the central Fourier projector is the
number of splitting paths to its black root. On six red strands it is N². -/
theorem scalar_rootProjector (ρ : Pivotal.Sign k) (r : ℕ) (t : A) :
    scalar I χ ρ (evenWord r) (rootProjector D χ r t) = (Fintype.card A : k)^r := by
  classical
  rw [← RedCells.rootIdempotent_even I χ τ H, RedCells.rootIdempotent, map_sum]
  simp only [scalar_matrixUnit, if_pos rfl, Option.isNone_some, Bool.false_eq_true, if_false,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_congr (evenIndexEquiv D r t)]
  simp

end
section
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ

/-- The full categorical closure at the ideal unit, for every diagram in B_n. -/
theorem ambientClosure_eq_weighted_trace (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n)
    (f : EndWord D (Word.redPower n hn)) :
    ambientClosure I χ ρ n hn f =
      (∑ t : Option S, (if t.isNone then Pivotal.redDimension ρ τ else 1) *
        Matrix.trace (RedBlocks.allBlocks I χ τ hτ.out _ f t)) •
          𝟙 (closureBoundary I χ (τ := τ)) := by
  rw [ambientClosure_eq_scalar, scalar_eq_weighted_trace]

end
end TYSemigroups.Diagram.RedPowerTrace
