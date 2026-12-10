import TYSemigroups.RedPowerPresentation
import TYSemigroups.DiagramTemperleyLieb

/-! The two channel projectors and the change of generators in §7C.1. -/

namespace TYSemigroups

variable {A k : Type*} [CommGroup A] [Field k]

/-- A choice of the nonidentity label for the order-two TY datum. -/
structure OrderTwoData (χ : TYBicharacter A k) where
  g : A
  ne_one : g ≠ 1
  cases : ∀ x : A, x = 1 ∨ x = g
  sign : χ.value g g = -1

namespace OrderTwoData

variable {χ : TYBicharacter A k} (T : OrderTwoData χ)

theorem g_mul_g : T.g * T.g = 1 := by
  rcases T.cases (T.g * T.g) with h | h
  · exact h
  · exact (T.ne_one (mul_left_cancel (h.trans (mul_one T.g).symm))).elim

variable [Fintype A]

/-- Build the order-two datum directly from a nonidentity label and the
cardinality. Nondegeneracy forces the sign of the nontrivial character. -/
def ofCardTwo (χ : TYBicharacter A k) (g : A) (hg : g ≠ 1)
    (hcard : Fintype.card A = 2) : OrderTwoData χ := by
  classical
  have hset : ({1, g} : Finset A) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard, Ne.symm hg])
  have split (x : A) : x = 1 ∨ x = g := by
    have hx : x ∈ ({1, g} : Finset A) := hset.symm ▸ Finset.mem_univ x
    simpa using hx
  have gg : g * g = 1 := by
    rcases split (g * g) with h | h
    · exact h
    · exact (hg (mul_left_cancel (h.trans (mul_one g).symm))).elim
  refine ⟨g, hg, split, ?_⟩
  have hs : χ.value g g * χ.value g g = 1 := by
    rw [← χ.value_mul_left, gg, χ.value_one_left]
  apply (mul_self_eq_one_iff.mp hs).resolve_left
  obtain ⟨b, hb⟩ := χ.nondegenerate g hg
  rcases split b with rfl | rfl
  · simp at hb
  · exact fun h => hb (Units.ext h)

open scoped Classical in
theorem univ_eq_pair : (Finset.univ : Finset A) = {1, T.g} := by
  ext x
  simpa using T.cases x

include T in
theorem card_eq_two : Fintype.card A = 2 := by
  classical
  change Finset.univ.card = _
  rw [T.univ_eq_pair]
  simp [Ne.symm T.ne_one]

theorem sum_eq_pair {M : Type*} [AddCommMonoid M] (f : A → M) :
    ∑ x, f x = f 1 + f T.g := by
  classical
  rw [T.univ_eq_pair]
  simp [Ne.symm T.ne_one]

variable {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

include T hτ in
theorem delta_ne_zero : τ⁻¹ ≠ 0 := by
  apply inv_ne_zero
  rintro rfl
  simp [T.card_eq_two] at hτ

include T hτ in
theorem delta_sq : (τ⁻¹)^2 = 2 := by
  have h : (2 : k) * τ^2 = 1 := by simpa [T.card_eq_two] using hτ
  rw [inv_pow, inv_eq_of_mul_eq_one_left h]

end OrderTwoData

namespace Diagram.RedSites

open CategoryTheory

variable {S : Type*} [Semigroup S] [Fintype A] (I : GroupIdeal A S)
    (χ : TYBicharacter A k) (T : OrderTwoData χ) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "ρ" => powerTemperleyLiebRepresentation I χ hτ
local notation "U" => TemperleyLieb.generator τ⁻¹

/-- The first equality of (7C.3) at any adjacent pair of red strands. -/
theorem orderTwo_channel_complete (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    1 = eOnPower D n hn i 1 + eOnPower D n hn i T.g := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d + 2 := ⟨n-2, by omega⟩
  exact (e_complete D d i).symm.trans (T.sum_eq_pair (e D d i))

include hτ in
/-- The second equality of (7C.3). The complementary projector uses the image
of the actual Temperley–Lieb generator. -/
theorem orderTwo_channel_complement (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    eOnPower D n hn i T.g = 1 - (τ⁻¹)⁻¹ • (ρ n hn (U i)) := by
  rw [powerTemperleyLiebRepresentation_generator, smul_smul,
    inv_mul_cancel₀ (T.delta_ne_zero hτ), one_smul]
  rw [orderTwo_channel_complete I χ T n hn i]
  abel

/-- The order-two clock is the difference of the two orthogonal channel projectors. -/
theorem orderTwo_clock_eq_difference (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    uOnPower D χ n hn i T.g = eOnPower D n hn i 1 - eOnPower D n hn i T.g := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d + 2 := ⟨n-2, by omega⟩
  change (∑ b, χ.value T.g b • e D d i b) = _
  rw [T.sum_eq_pair]
  rw [T.sign]
  simp [TYBicharacter.value, sub_eq_add_neg, eOnPower]

include hτ in
/-- Change from the placed cup–cap generator to the order-two clock. -/
theorem orderTwo_clock_eq_scaled_generator (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    uOnPower D χ n hn i T.g = τ⁻¹ • (ρ n hn (U i)) - 1 := by
  rw [orderTwo_clock_eq_difference I χ T, powerTemperleyLiebRepresentation_generator,
    smul_smul, ← sq, T.delta_sq hτ, two_smul k,
    orderTwo_channel_complete I χ T n hn i]
  abel

include hτ in
/-- Inverse change from the order-two clock to the placed cup–cap generator. -/
theorem orderTwo_generator_eq_scaled_clock (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    ρ n hn (U i) = (τ⁻¹)⁻¹ • (1 + uOnPower D χ n hn i T.g) := by
  rw [orderTwo_clock_eq_scaled_generator I χ T hτ]
  rw [add_sub_cancel _ _, smul_smul, inv_mul_cancel₀ (T.delta_ne_zero hτ), one_smul]

include T hτ in
/-- The ordered basis of Theorem 6C.1 counts binary choices at the n−1 sites. -/
theorem orderTwo_finrank [Fintype S] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank k (End (Object.mk (R := D) (Word.redPower n (by omega)))) = 2 ^ (n-1) := by
  rw [Module.finrank_eq_card_basis (powerOrderedBasis I χ hτ n hn)]
  simp [T.card_eq_two]

end Diagram.RedSites
end TYSemigroups
