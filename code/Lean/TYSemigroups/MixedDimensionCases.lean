import TYSemigroups.MixedHomDimension

/-! The individual cases of the closed dimension formula on nonempty words
in Proposition 5E.3. The black products use only semigroup multiplication. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (U V : Word S)

local notation "D" => globalRelations I χ τ

include hτ

open scoped Classical in
theorem finrank_black_black {s t : S} (hu : U.blackProduct = some s)
    (hv : V.blackProduct = some t) :
    Module.finrank k (Hom D U V) = if s = t then 1 else 0 := by
  rw [mixedWord_finrank I χ τ hτ]
  simp [mixedHomDimension, Word.redCount_eq_zero_of_blackProduct hu, Word.redCount_eq_zero_of_blackProduct hv, hu, hv]

theorem finrank_same_parity (hu : 0 < U.redCount) (hv : 0 < V.redCount)
    (h : U.redCount % 2 = V.redCount % 2) :
    Module.finrank k (Hom D U V) = Fintype.card A ^ ((U.redCount + V.redCount) / 2 - 1) := by
  rw [mixedWord_finrank I χ τ hτ]
  simp [mixedHomDimension, Nat.ne_of_gt hu, Nat.ne_of_gt hv, h]

theorem finrank_opposite_parity (h : U.redCount % 2 ≠ V.redCount % 2) :
    Module.finrank k (Hom D U V) = 0 := by
  rw [mixedWord_finrank I χ τ hτ]
  by_cases hu : U.redCount = 0
  · have hv : V.redCount ≠ 0 := by omega
    have ho : V.redCount % 2 ≠ 0 := by omega
    simp [mixedHomDimension, hu, hv, ho]
  by_cases hv : V.redCount = 0
  · have ho : U.redCount % 2 ≠ 0 := by omega
    simp [mixedHomDimension, hu, hv, ho]
  simp [mixedHomDimension, hu, hv, h]

open scoped Classical in
/-- An all-black source and a positive even number of red outputs. Membership
is in the embedded ideal of the ambient semigroup. -/
theorem finrank_black_even {s : S} (hu : U.blackProduct = some s) {r : ℕ}
    (hr : 0 < r) (hv : V.redCount = 2 * r) :
    Module.finrank k (Hom D U V) =
      if s ∈ Set.range I.incl then Fintype.card A ^ (r - 1) else 0 := by
  rw [mixedWord_finrank I χ τ hτ]
  have hq : 2 * r ≠ 0 := by omega
  simp [mixedHomDimension, Word.redCount_eq_zero_of_blackProduct hu, hv, hq, hu, Set.mem_range]

open scoped Classical in
/-- The opposite order, with the pure black word as target. -/
theorem finrank_even_black {t : S} (hv : V.blackProduct = some t) {r : ℕ}
    (hr : 0 < r) (hu : U.redCount = 2 * r) :
    Module.finrank k (Hom D U V) =
      if t ∈ Set.range I.incl then Fintype.card A ^ (r - 1) else 0 := by
  rw [mixedWord_finrank I χ τ hτ]
  have hp : 2 * r ≠ 0 := by omega
  simp [mixedHomDimension, hu, Word.redCount_eq_zero_of_blackProduct hv, hp, hv, Set.mem_range]

end TYSemigroups.Diagram
