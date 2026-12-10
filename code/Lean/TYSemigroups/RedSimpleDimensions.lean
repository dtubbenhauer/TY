import TYSemigroups.RedCellRoots
import TYSemigroups.RedCellColumns

/-! The dimensions of the splitting-tree modules and the number of their
occurring roots, in the parity conventions of Proposition 6D.4. -/

namespace TYSemigroups.Diagram.RedCells
open RedPath
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

include hτ
/-- The sole odd column module has one basis vector per freely chosen prefix tuple. -/
theorem odd_simple_finrank (r : ℕ) :
    Module.finrank k (Column D (oddWord r) none) = Fintype.card A ^ r := by
  rw [Module.finrank_eq_card_basis (splitBasis I χ τ hτ _ _),
    ← Fintype.card_congr (oddIndexEquiv D r)]
  simp

/-- In even degree every ideal label gives a column of the indicated dimension. -/
theorem even_simple_finrank (r : ℕ) (hr : 1 ≤ r) (t : A) :
    Module.finrank k (Column D (Word.redPower (2*r) (by omega)) (some (I.incl t))) =
      Fintype.card A ^ (r-1) := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  change Module.finrank k (Column D (evenWord s) (some (I.incl t))) = Fintype.card A ^ s
  rw [Module.finrank_eq_card_basis (splitBasis I χ τ hτ _ _),
    ← Fintype.card_congr (evenIndexEquiv D s t)]
  simp

/-- At length one the basis consists of the identity splitting of the red strand. -/
theorem one_simple_finrank :
    Module.finrank k (Column D (Word.redPower 1 (by decide)) none) = 1 := by
  simpa using odd_simple_finrank I χ τ hτ 0

end TYSemigroups.Diagram.RedCells
