import TYSemigroups.QuadraticCoordinates
import TYSemigroups.BalanceClassification
import TYSemigroups.RedCrossingSquare

/-! The complex coordinate list of §8G parametrizes the braidings on the
actual additive diagrams. The normalization sign and pivotal sign are independent. -/
namespace TYSemigroups.QuadraticCoordinates
open Diagram Diagram.Braiding CategoryTheory
noncomputable section
variable {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : B.IsSymm) (hu : IsUnit B)
local notation "χ" => bicharacter B hs hu
variable {τ : ℂ} (H : (Fintype.card (Labels n) : ℂ) * τ^2 = 1)

include H in
/-- The two choices of crossing normalization for a fixed coordinate refinement. -/
theorem two_beta_choices (ℓ : Bits n) :
    Nat.card {β : ℂˣ // (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss} = 2 := by
  let Q := refinement B hs hu ℓ
  let E := TYBicharacter.parametersSignEquiv χ H
  let p := E.symm (Q, Pivotal.plusSign ℂ)
  have hp : p.toRefinement = Q := rfl
  have hβ : (p.β : ℂ)^2 = τ * Q.gauss := by rw [← hp]; exact p.beta_sq
  let e : Pivotal.Sign ℂ ≃ {β : ℂˣ // (β : ℂ)^2 = τ * Q.gauss} := {
    toFun s := ⟨s.val * p.β, by rw [Units.val_mul, mul_pow, Pivotal.val_sq, one_mul, hβ]⟩
    invFun b := ⟨b.val / p.β, Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, div_pow, Units.val_one]
      rw [b.property, ← hβ, div_self (pow_ne_zero _ p.β.ne_zero)])⟩
    left_inv s := Subtype.ext (mul_div_cancel_right _ _)
    right_inv b := Subtype.ext (div_mul_cancel _ _) }
  rw [← Nat.card_congr e, Pivotal.card_sign]
  simp

theorem label_square (x : Labels n) : x*x=1 := by
  change x.toAdd + x.toAdd = 0
  funext i
  exact CharTwo.add_self_eq_zero _

variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal (Labels n) S)
    (hc : ∀ s t : S, s*t=t*s)
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

/-- All actual braidings are indexed by the binary linear term and the sign
of a square root of the normalized Gauss sum. -/
def diagramEquiv : (P).Braiding ≃ Bits n × Pivotal.Sign ℂ :=
  ((diagramBraidingEquiv I χ H hc label_square).trans (TYBicharacter.parametersSignEquiv χ H)).trans
    (Equiv.prodCongr (refinementEquiv B hs hu).symm (Equiv.refl _))

/-- Construct with a *specified* choice of β, so that the diagram need not use
any convention for a distinguished complex square root. -/
def diagramBraiding (ℓ : Bits n) (β : ℂˣ)
    (hβ : (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss) : (P).Braiding :=
  (diagramBraidingEquiv I χ H hc label_square).symm ⟨refinement B hs hu ℓ, β, hβ⟩

theorem coordinate_parameters (ℓ : Bits n) (β : ℂˣ)
    (hβ : (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss) :
    parametersOfDiagram I χ H (diagramBraiding B hs hu H I hc ℓ β hβ) =
      ⟨refinement B hs hu ℓ, β, hβ⟩ :=
  (diagramBraidingEquiv I χ H hc label_square).apply_symm_apply _

theorem coordinate_red_crossing (ℓ : Bits n) (β : ℂˣ)
    (hβ : (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss) :
    redCrossing I χ (diagramBraiding B hs hu H I hc ℓ β hβ) =
      ∑ a : Labels n, ((β : ℂ) / (formula B ℓ a.toAdd : ℂ)) • RedSites.binary D a := by
  rw [redCrossing_eq_sum I χ H, coordinate_parameters B hs hu H I hc]
  rfl

theorem coordinate_red_twist (ℓ : Bits n) (β : ℂˣ)
    (hβ : (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss) (ρ : Pivotal.Sign ℂ) :
    ((diagramBalanceEquiv I χ H (diagramBraiding B hs hu H I hc ℓ β hβ)).symm ρ).val.hom.app
        (balanceStrand I χ (τ := τ) none) = ((ρ.val : ℂ) / (β : ℂ)) • 𝟙 _ := by
  rw [balance_red I χ H, Equiv.apply_symm_apply, coordinate_parameters B hs hu H I hc]

end
end TYSemigroups.QuadraticCoordinates
