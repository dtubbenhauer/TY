import TYSemigroups.OrderedFourierClosure
import TYSemigroups.RedPowerMarkov

/-! Proposition 7G.1, equation (7G.2): the scalar of the normalized pivotal
closure on the ordered Fourier basis. -/

namespace TYSemigroups.Diagram.RedPowerTrace
open RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [h : Fact ((Fintype.card A : k) * τ^2 = 1)] (ρ : Pivotal.Sign k)
local notation "D" => globalRelations I χ τ

omit [Fintype S] in
open scoped Classical in
/-- Equation (7G.2) for all positive powers, including the empty ordered
product in the endomorphisms of a single red strand. -/
theorem normalized_powerOrderedWord (n : ℕ) (hn : 0 < n) (v : Fin (n-1) → A) :
    normalized I χ ρ n hn (powerOrderedWord D χ n hn v) =
      ∏ i, (if v i = 1 then (1:k) else 0) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [powerOrderedWord_one, normalized_one]
      simp
    | succ d =>
      exact orderedWord_of_last_site I χ h.out
        (fun d => normalized I χ (τ := τ) ρ (d+2) (by omega))
        (normalized_pair I χ ρ) (normalized_last I χ ρ) d v

open scoped Classical in
/-- The value on the existing basis of Theorem 6C.1. -/
theorem normalized_powerOrderedBasis (n : ℕ) (hn : 2 ≤ n) (v : Fin (n-1) → A) :
    normalized I χ ρ n (by omega) (powerOrderedBasis I χ h.out n hn v) =
      if ∀ i, v i = 1 then 1 else 0 := by
  rw [← powerOrderedWord_eq_basis, normalized_powerOrderedWord, Fintype.prod_boole]
  split_ifs <;> rfl

/-- On an arbitrary diagram coupon, the normalized closure reads out the
coefficient of the identity tuple in the Fourier basis. -/
theorem normalized_eq_identityCoordinate (n : ℕ) (hn : 2 ≤ n) :
    normalized I χ (τ := τ) ρ n (by omega) = (powerOrderedBasis I χ h.out n hn).coord (fun _ => 1) := by
  classical
  apply (powerOrderedBasis I χ h.out n hn).ext
  intro v
  rw [normalized_powerOrderedBasis]
  by_cases hv : ∀ i, v i = 1
  · rw [if_pos hv]
    have eq : v = fun _ => 1 := funext hv
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq, if_pos rfl, if_true]
  · rw [if_neg hv]
    have ne : v ≠ fun _ => 1 := fun e => hv (fun i => congrFun e i)
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg ne, if_neg ne.symm]

end TYSemigroups.Diagram.RedPowerTrace
