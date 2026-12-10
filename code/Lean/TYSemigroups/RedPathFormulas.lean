import TYSemigroups.RedPathAction

/-! The two formulas of Lemma 6B.3, as equalities between splitting diagrams.
Writing `j : Fin r` counts free coordinates starting at zero. The clock
uses the quotient of consecutive prefixes; its two one-based strand
positions are `2*j+1` and `2*j+2`. The shift uses the following site. -/
namespace TYSemigroups.Diagram.RedPath
open RedSites RedClock
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "Jₑ" => (fun r t a => CombFamily.J (fixedComb D) (evenIndexEquiv D r t a))
local notation "Jₒ" => (fun r a => CombFamily.J (fixedComb D) (oddIndexEquiv D r a))

include hτ

/-- Odd diagram power, paper site `2*j+1`. -/
theorem odd_clock (r : ℕ) (j : Fin (r+1)) (x : A) (a : Fin (r+1) → A) :
    compQ D (Jₒ (r+1) a) (u D χ (2*r+1) ⟨2*j.val, by omega⟩ x) =
      χ.value x ((prefixLabel 1 a j.val)⁻¹ * a j) • Jₒ (r+1) a := by
  have H := odd_action I χ hτ r ⟨2*j.val, by omega⟩ x a
  simpa [actionWeight,actionTarget,prefixLabel,j.isLt] using H

/-- Odd diagram power, paper site `2*j+2`. -/
theorem odd_shift (r : ℕ) (j : Fin (r+1)) (x : A) (a : Fin (r+1) → A) :
    compQ D (Jₒ (r+1) a) (u D χ (2*r+1) ⟨2*j.val+1, by omega⟩ x) =
      Jₒ (r+1) (Function.update a j (x⁻¹ * a j)) := by
  have H := odd_action I χ hτ r ⟨2*j.val+1, by omega⟩ x a
  simpa [actionWeight,actionTarget,show (2*j.val+1)%2 = 1 by omega,
    show (2*j.val+1)/2 = j.val by omega,j.isLt] using H

/-- Even diagram power, paper site `2*j+1`. For the last site the new
prefix is the fixed endpoint `t`; for the first the previous prefix is the ideal unit. -/
theorem even_clock (r : ℕ) (j : Fin (r+1)) (x t : A) (a : Fin r → A) :
    compQ D (Jₑ r t a) (u D χ (2*r) ⟨2*j.val, by omega⟩ x) =
      χ.value x ((prefixLabel t a j.val)⁻¹ * prefixLabel t a (j.val+1)) • Jₑ r t a := by
  have H := even_action I χ hτ r ⟨2*j.val, by omega⟩ x t a
  simpa [actionWeight,actionTarget] using H

/-- Even diagram power, paper site `2*j+2`. Every shift acts on a free prefix. -/
theorem even_shift (r : ℕ) (j : Fin r) (x t : A) (a : Fin r → A) :
    compQ D (Jₑ r t a) (u D χ (2*r) ⟨2*j.val+1, by omega⟩ x) =
      Jₑ r t (Function.update a j (x⁻¹ * a j)) := by
  have H := even_action I χ hτ r ⟨2*j.val+1, by omega⟩ x t a
  simpa [actionWeight,actionTarget,show (2*j.val+1)%2 = 1 by omega,
    show (2*j.val+1)/2 = j.val by omega,j.isLt] using H

end TYSemigroups.Diagram.RedPath
