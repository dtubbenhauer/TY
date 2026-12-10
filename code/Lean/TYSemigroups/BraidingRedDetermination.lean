import TYSemigroups.RedCrossingSquare
import TYSemigroups.BlackStrandAction

/-! In the fixed normal gauge, the actual crossing of two red strands
determines the braiding on every pair of finite sums of diagram words. -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- The channel idempotent reads one weight of a diagonal coupon. -/
theorem diagonal_mul_binary (f : A → k) (a : A) :
    diagonal R f * binary R a = f a • binary R a := by
  classical
  simp only [diagonal, Finset.sum_mul, smul_mul_assoc, binary_mul, smul_ite, smul_zero]
  simp

/-- The weights of a diagonal two-red diagram are determined by its class
in the presented category. Every binary idempotent is nonzero there. -/
theorem diagonal_injective (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2=1) :
    Function.Injective (diagonal (globalRelations I χ τ)) := by
  intro f g eq
  funext a
  apply smul_left_injective k (binary_ne_zero I χ H a)
  have read := congrArg (fun z : B (globalRelations I χ τ) 0 =>
    z * binary (globalRelations I χ τ) a) eq
  simpa only [diagonal_mul_binary] using read

end TYSemigroups.Diagram.BlackStrand

namespace TYSemigroups.Diagram.Braiding

open RedSites BlackStrand

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)

local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

/-- Reading a single surviving projector recovers its crossing eigenvalue. -/
theorem redCrossing_mul_binary (c : (P).Braiding) (a : A) :
    redCrossing I χ c * binary D a =
      (((parametersOfDiagram I χ H c).β : k) / ((parametersOfDiagram I χ H c).q a : k)) •
        binary D a := by
  rw [redCrossing_eq_sum I χ H c]
  exact diagonal_mul_binary D _ a

include H in
/-- The map from all actual additive diagram braidings to the endomorphism
of the two-red word is injective over the given field. -/
theorem redCrossing_injective :
    Function.Injective (redCrossing I χ (τ := τ)) := by
  intro c c' eq
  let p := parametersOfDiagram I χ H c
  let p' := parametersOfDiagram I χ H c'
  have weights (a : A) : p.β / p.q a = p'.β / p'.q a := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val]
    apply smul_left_injective k (binary_ne_zero I χ H a)
    exact (redCrossing_mul_binary I χ H c a).symm.trans
      ((congrArg (fun z : B D 0 => z * binary D a) eq).trans (redCrossing_mul_binary I χ H c' a))
  have beta : p.β = p'.β := by
    simpa only [p.toRefinement.q_one, p'.toRefinement.q_one, div_one] using weights 1
  have same : p = p' := by
    apply TYBicharacter.BraidingParameters.ext
    · funext a
      apply (div_right_inj (a := p'.β)).mp
      simpa only [beta] using weights a
    · exact beta
  exact (diagramBraidingEquiv I χ H (commutative_of_braiding I χ H c)
    (exponent_two_of_braiding I χ H c)).injective same

include H in
/-- Equality on the two-red word is a complete test for equality of braidings. -/
theorem redCrossing_eq_iff (c c' : (P).Braiding) :
    redCrossing I χ c = redCrossing I χ c' ↔ c = c' :=
  (redCrossing_injective I χ H).eq_iff

end TYSemigroups.Diagram.Braiding
