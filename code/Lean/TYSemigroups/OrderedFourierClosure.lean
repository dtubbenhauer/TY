import TYSemigroups.RedPowerPresentation
import Mathlib.Data.List.OfFn

/-! The ordered Fourier word with its last site exposed. Algebra multiplication
is the multiplication of the diagram endomorphism algebra throughout. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k) (χ : TYBicharacter A k)

/-- The (6C.5) ordered product, including its empty product on a single strand. -/
noncomputable def powerOrderedWord (n : ℕ) (hn : 0 < n) (x : Fin (n-1) → A) :
    EndWord R (Word.redPower n hn) :=
  match n, hn, x with
  | 1, _, _ => 1
  | d+2, _, v => (List.ofFn fun i => u R χ d i (v i)).prod

@[simp] theorem powerOrderedWord_one (x : Fin (1-1) → A) :
    powerOrderedWord R χ 1 (by decide) x = 1 := rfl

theorem powerOrderedWord_two (v : Fin 1 → A) :
    powerOrderedWord R χ 2 (by decide) v = u R χ 0 0 (v 0) := by
  simp [powerOrderedWord, List.ofFn_succ]

/-- Removing the last generator leaves exactly the previous ordered product
with an unchanged red strand on the right. -/
theorem powerOrderedWord_succ (d : ℕ) (v : Fin (d+2) → A) :
    powerOrderedWord R χ (d+3) (by omega) v =
      extend R d (powerOrderedWord R χ (d+2) (by omega) (fun i => v i.castSucc)) *
        u R χ (d+1) (Fin.last (d+1)) (v (Fin.last (d+1))) := by
  change (List.ofFn (fun i : Fin (d+2) => u R χ (d+1) i (v i))).prod =
    extend R d (List.ofFn (fun i : Fin (d+1) => u R χ d i (v i.castSucc))).prod * _
  rw [List.ofFn_succ', List.prod_concat, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, u_castSucc]

open scoped Classical in
/-- Fourier expansion on any one site of a diagram with a preceding coupon.
This gives the last-site recurrence from the closed projector calculation. -/
theorem close_fourier_site (d : ℕ) (i : Fin (d+1)) (L : B R d →ₗ[k] k)
    (f : B R d) (w : k) (hw : ∀ b, L (f * e R d i b) = w) (x : A) :
    L (f * u R χ d i x) = (if x = 1 then (Fintype.card A : k) else 0) * w := by
  simp only [u, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hw,
    smul_eq_mul, ← Finset.sum_mul, χ.character_sum]

variable (I) [Fintype S] {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

theorem powerOrderedWord_eq_basis (n : ℕ) (hn : 2 ≤ n) (v : Fin (n-1) → A) :
    powerOrderedWord D χ n (by omega) v = powerOrderedBasis I χ hτ n hn v := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  rw [powerOrderedBasis_apply]
  rfl

omit [Fintype S] in
include hτ in
open scoped Classical in
/-- Closing an ordered word by discarding successive rightmost projectors
computes its identity coefficient. Here the inputs are the scalar closures on
two strands and the projector recurrence; no values on Fourier words enter. -/
theorem orderedWord_of_last_site
    (L : ∀ d, B D d →ₗ[k] k)
    (pair : ∀ b, L 0 (binary D b) = (Fintype.card A : k)⁻¹)
    (step : ∀ d (f : B D d) b, L (d+1) (extend D d f * e D (d+1) (Fin.last (d+1)) b) =
      (Fintype.card A : k)⁻¹ * L d f)
    (d : ℕ) (v : Fin (d+1) → A) :
    L d (powerOrderedWord D χ (d+2) (by omega) v) =
      ∏ i, (if v i = 1 then (1:k) else 0) := by
  have hN : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at hτ
  induction d with
  | zero =>
    rw [powerOrderedWord_two]
    have h := close_fourier_site D χ 0 0 (L 0) 1 _ (fun b => by
      rw [one_mul]; exact pair b) (v 0)
    by_cases hx : v 0 = 1 <;> simpa [hx, hN] using h
  | succ d ih =>
    rw [powerOrderedWord_succ, Fin.prod_univ_castSucc]
    let f := powerOrderedWord D χ (d+2) (by omega) (fun i => v i.castSucc)
    rw [close_fourier_site D χ (d+1) (Fin.last _) (L _) (extend D d f) _ (step d f)]
    have hf := ih (fun i => v i.castSucc)
    change L d f = _ at hf
    rw [hf]
    split_ifs <;> simp [hN, ← mul_assoc]

end TYSemigroups.Diagram.RedSites
