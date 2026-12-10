import TYSemigroups.AbsorptionComparison
import TYSemigroups.Examples.ComplexCyclicData

/-! # Closing the complex order-three comparison, Example 7G.4 -/
open CategoryTheory
namespace TYSemigroups.Examples.ComplexCyclic
open Diagram Diagram.RedSites Diagram.AbsorptionComparison
noncomputable section

variable {S : Type*} [Semigroup S] (I : GroupIdeal C₃ S) (ν : ℂ)
local notation "D" => globalRelations I χ₃ (τ₃ ν)

private theorem sum_three {M : Type*} [AddCommMonoid M] (v : C₃ → M) :
    ∑ a, v a = v 1 + v g₃ + v (g₃^2) :=
  Fin.sum_univ_three (fun i : Fin 3 => v (Multiplicative.ofAdd (show ZMod 3 from i)))

/-- Compare the two ways of absorbing the middle black strand. The result is
an equality in the two-red diagram endomorphism algebra for any ambient label
retracting to the group generator. -/
theorem absorption_generator (s : S) (hs : I.retraction s = g₃) :
    (right I χ₃ (τ:=τ₃ ν) s).inv ≫ (left I χ₃ s).hom =
      binary D 1 + (ζ^2) • binary D g₃ + ζ • binary D (g₃^2) := by
  rw [left_eq_weighted_right, Iso.inv_hom_id_assoc, hs, sum_three]
  have hχ : χ₃.value g₃ (g₃^2) = ζ^2 := by simpa using χ₃_powers 1 2
  have he : χ₃.value g₃ 1 = 1 := by simp [TYBicharacter.value]
  simp only [he, inv_one, one_smul, χ₃_generator, ζ_inv, hχ, ← ζ_inv, inv_inv]

/-- The local pivotal closure of the comparison is zero in `End(e)`, for
either normalization and every pivotal sign. -/
theorem absorption_generator_closure (s : S) (hs : I.retraction s = g₃)
    (hν : ν^2 = 1) (ρ : Pivotal.Sign ℂ) :
    PivotalClosure.closePair I χ₃ (ρ.val : ℂ)
      ((right I χ₃ (τ:=τ₃ ν) s).inv ≫ (left I χ₃ s).hom) = 0 := by
  rw [close_comparison I χ₃ (norm₃ ν hν), hs]
  simp [show g₃ ≠ 1 by decide]

/-- Closing the three displayed projectors gives the same zero morphism. -/
theorem absorption_projectors_closure (hν : ν^2 = 1) (ρ : Pivotal.Sign ℂ) :
    PivotalClosure.closePair I χ₃ (ρ.val : ℂ)
      (binary D 1 + (ζ^2) • binary D g₃ + ζ • binary D (g₃^2)) = 0 := by
  rw [← absorption_generator I ν (I.incl g₃) (I.retraction_incl g₃)]
  exact absorption_generator_closure I ν _ (I.retraction_incl g₃) hν ρ

end
end TYSemigroups.Examples.ComplexCyclic
