import TYSemigroups.RedCrossingSquare
import TYSemigroups.ComplexOrderTwo
import TYSemigroups.Examples.BraidingOutsideIdeal

/-! Lemma 8C.3. Resolve the two actual crossings into the identity and the
composite of the normalized cap and the splitting cup at the ideal identity. -/
namespace TYSemigroups.Diagram.Braiding
open RedSites
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ

/-- The cup–cap on the two-red word factors through the simple at the ideal unit. -/
def skeinCupCap : B D 0 :=
  compQ D (RedDuality.cap I χ I.localUnit rfl) (RedDuality.cup I χ I.localUnit rfl)

theorem skeinCupCap_eq :
    skeinCupCap I χ (τ := τ) = τ⁻¹ • binary D 1 := by
  unfold skeinCupCap RedDuality.cap
  rw [map_smul, LinearMap.smul_apply]
  rfl

variable (T : OrderTwoData χ) (H : (Fintype.card A : k) * τ^2=1)

include H in
/-- Resolve any two-channel endomorphism with arbitrary eigenvalues. -/
theorem skein_diagonal (w : A → k) :
    (∑ a, w a • binary D a) =
      w T.g • (1 : B D 0) + ((w 1 - w T.g) * τ) • skeinCupCap I χ := by
  have he : (1 : B D 0) = binary D 1 + binary D T.g :=
    (ThreeRedTrees.binary_complete D).symm.trans (T.sum_eq_pair (binary D))
  have hn : τ ≠ 0 := by rintro rfl; simp at H
  rw [T.sum_eq_pair, skeinCupCap_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hn,
    mul_one, he, smul_add, sub_smul]
  abel

variable [Fintype S] (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
def skeinWeight (a : A) : k :=
  ((parametersOfDiagram I χ H c).β : k) / ((parametersOfDiagram I χ H c).q a : k)

theorem positive_crossing_skein :
    redCrossing I χ c = skeinWeight I χ H c T.g • (1 : B D 0) +
      ((skeinWeight I χ H c 1 - skeinWeight I χ H c T.g) * τ) • skeinCupCap I χ :=
  (redCrossing_eq_sum I χ H c).trans (skein_diagonal I χ T H _)

theorem negative_crossing_skein :
    (redCrossingUnit I χ c).inv = (skeinWeight I χ H c T.g)⁻¹ • (1 : B D 0) +
      (((skeinWeight I χ H c 1)⁻¹ - (skeinWeight I χ H c T.g)⁻¹) * τ) • skeinCupCap I χ :=
  (redCrossingUnit_inv_eq_sum I χ H c).trans (skein_diagonal I χ T H _)

end
end TYSemigroups.Diagram.Braiding

namespace TYSemigroups.ComplexOrderTwo.Skein
open Diagram Diagram.Braiding Diagram.RedSites
open Examples.BraidingOutsideIdeal (beta parameters q)
noncomputable section
variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) (hc : ∀ s t : S, s*t=t*s)
local notation "H" => normalization sqrtTwo_sq
local notation "D" => globalRelations I bicharacter sqrtTwo⁻¹
local notation "U" => skeinCupCap I bicharacter (τ := sqrtTwo⁻¹)

private theorem sq_one : ∀ a : C₂, a*a=1 := by decide

/-- The fixed complex data of §8C, extended to any commutative ambient semigroup. -/
def braiding : (additiveSemigroupal D).Braiding :=
  (diagramBraidingEquiv I bicharacter H hc sq_one).symm parameters

private theorem params : parametersOfDiagram I bicharacter H (braiding I hc) = parameters :=
  (diagramBraidingEquiv I bicharacter H hc sq_one).apply_symm_apply _

private theorem qg : (parameters.q g : ℂ) = -Complex.I := by
  simp only [parameters, q, if_neg g_ne_one]
  rfl

/-- Positive crossing with β = exp(-πi/8) and q(g) = -i. -/
theorem positive :
    redCrossing I bicharacter (braiding I hc) =
      (beta : ℂ) • (Complex.I • (1 : B D 0) + ((1-Complex.I)/sqrtTwo) • U) := by
  have h := TYSemigroups.Diagram.Braiding.positive_crossing_skein I bicharacter data H (braiding I hc)
  unfold skeinWeight at h
  rw [params] at h
  change redCrossing I bicharacter _ = ((beta : ℂ)/(parameters.q g : ℂ)) • _ +
    ((((beta : ℂ)/(parameters.q 1 : ℂ)) - (beta : ℂ)/(parameters.q g : ℂ)) * sqrtTwo⁻¹) • U at h
  rw [qg, parameters.toRefinement.q_one, Units.val_one, div_one] at h
  rw [h, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> simp [div_eq_mul_inv, Complex.inv_I]
  ring

/-- Negative crossing in the same quotient and with the same cup and cap. -/
theorem negative :
    (redCrossingUnit I bicharacter (braiding I hc)).inv =
      (beta : ℂ)⁻¹ • ((-Complex.I) • (1 : B D 0) + ((1+Complex.I)/sqrtTwo) • U) := by
  have h := TYSemigroups.Diagram.Braiding.negative_crossing_skein I bicharacter data H (braiding I hc)
  unfold skeinWeight at h
  rw [params] at h
  change _ = ((beta : ℂ)/(parameters.q g : ℂ))⁻¹ • (1 : B D 0) +
    ((((beta : ℂ)/(parameters.q 1 : ℂ))⁻¹ - ((beta : ℂ)/(parameters.q g : ℂ))⁻¹) * sqrtTwo⁻¹) • U at h
  rw [qg, parameters.toRefinement.q_one, Units.val_one, div_one] at h
  rw [h, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> simp [div_eq_mul_inv, Complex.inv_I] <;> ring

include hc in
/-- The two displayed linear combinations cancel in the diagram algebra. -/
theorem cancellation :
    ((beta : ℂ) • (Complex.I • (1 : B D 0) + ((1-Complex.I)/sqrtTwo) • U)) *
      ((beta : ℂ)⁻¹ • ((-Complex.I) • (1 : B D 0) + ((1+Complex.I)/sqrtTwo) • U)) = 1 := by
  rw [← positive I hc, ← negative I hc]
  exact (redCrossingUnit I bicharacter (braiding I hc)).val_inv

end
end TYSemigroups.ComplexOrderTwo.Skein
