import TYSemigroups.RedAdjacent
import TYSemigroups.RedDisjoint
import Mathlib.Tactic.FieldSimp

/-! Proposition 7C.1. The Temperley–Lieb generators are the scaled local-unit
channel projectors in the presented endomorphism algebra on positive red powers. -/

namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- The generator on strands `i.val+1,i.val+2` of the `d+2` strand object.
The label `1 : A` indexes the identity of the group ideal. -/
noncomputable def tlGenerator (δ : k) (d : ℕ) (i : Fin (d+1)) : B R d :=
  δ • e R d i 1

/-- The quadratic Temperley–Lieb relation. -/
theorem tlGenerator_sq (δ : k) (d : ℕ) (i : Fin (d+1)) :
    tlGenerator R δ d i * tlGenerator R δ d i = δ • tlGenerator R δ d i := by
  classical
  simp only [tlGenerator, smul_mul_smul_comm, e_mul, if_true, smul_smul]

/-- Disjoint Temperley–Lieb generators commute. -/
theorem tlGenerator_distant (δ : k) (d : ℕ) (i j : Fin (d+1)) (h : i.val + 1 < j.val) :
    Commute (tlGenerator R δ d i) (tlGenerator R δ d j) := by
  have hcomm := place_disjoint R d i j h (binary R 1) (binary R 1)
  change (δ • e R d i 1) * (δ • e R d j 1) = (δ • e R d j 1) * (δ • e R d i 1)
  simpa only [smul_mul_smul_comm] using congrArg ((δ * δ) • ·) hcomm.eq

variable (χ : TYBicharacter A k)

private theorem e_one_u (d : ℕ) (i : Fin (d+1)) (x : A) :
    e R d i 1 * u R χ d i x = e R d i 1 ∧ u R χ d i x * e R d i 1 = e R d i 1 := by
  classical
  simp only [u, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e_mul,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, TYBicharacter.value, map_one, Units.val_one, one_smul, and_self]

/-- If a projector selects eigenvalue one for a clock and a second operator
has nontrivial commutation scalar with that clock, its compression vanishes. -/
private theorem compression_zero {C : Type*} [Ring C] [Algebra k C] (p u v : C) {a : k}
    (ha : a ≠ 1) (hu : p * u = p ∧ u * p = p) (hv : u * v = a • (v * u)) :
    p * v * p = 0 := by
  have h : p * v * p = a • (p * v * p) := calc
    _ = p * (u * v) * p := by rw [← mul_assoc p u v, hu.1]
    _ = _ := by rw [hv, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc, hu.2]
  have hz : (a - 1) • (p * v * p) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

variable (I) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

include hτ

private theorem e_one_sandwich_u (d : ℕ) (i j : Fin (d+1)) (h : i.val+1=j.val)
    (y : A) (hy : y ≠ 1) :
    e D d i 1 * u D χ d j y * e D d i 1 = 0 ∧
    e D d j 1 * u D χ d i y * e D d j 1 = 0 := by
  obtain ⟨x, hx⟩ := χ.nondegenerate y hy
  have hn : χ.value y x ≠ 1 := fun h => hx (Units.ext h)
  constructor
  · apply compression_zero _ (u D χ d i x) _ (a := (χ.value x y)⁻¹)
    · simpa only [inv_ne_one, χ.value_symm x y] using hn
    · exact e_one_u D χ d i x
    · exact u_adjacent I χ hτ d i j h x y
  · apply compression_zero _ (u D χ d j x) _ hn (e_one_u D χ d j x)
    rw [u_adjacent I χ hτ d i j h y x, smul_smul,
      mul_inv_cancel₀ (show χ.value y x ≠ 0 from (χ.pairing y x).ne_zero), one_smul]

/-- Compression by the local-unit channel on an adjacent pair, in both
orders. Only the trivial Fourier mode survives. -/
theorem e_one_adjacent (d : ℕ) (i j : Fin (d+1)) (h : i.val+1=j.val) :
    e D d i 1 * e D d j 1 * e D d i 1 = τ^2 • e D d i 1 ∧
    e D d j 1 * e D d i 1 * e D d j 1 = τ^2 • e D d j 1 := by
  classical
  have hn : (Fintype.card A : k) ≠ 0 := by intro z; simp [z] at hτ
  have hnorm : (Fintype.card A : k)⁻¹ = τ^2 := by
    rw [inv_eq_one_div, div_eq_iff hn, mul_comm, hτ]
  have avg (l : Fin (d+1)) : e D d l 1 = τ^2 • ∑ y : A, u D χ d l y := by
    simpa only [TYBicharacter.value, map_one, Units.val_one, inv_one, one_smul, hnorm] using
      fourier_inversion D χ hτ d l 1
  have compress (s t : Fin (d+1))
      (off : ∀ y : A, y ≠ 1 → e D d s 1 * u D χ d t y * e D d s 1 = 0) :
      e D d s 1 * e D d t 1 * e D d s 1 = τ^2 • e D d s 1 := by
    calc
      _ = e D d s 1 * (τ^2 • ∑ y : A, u D χ d t y) * e D d s 1 :=
        congrArg (fun z => e D d s 1 * z * e D d s 1) (avg t)
      _ = τ^2 • ∑ y : A, e D d s 1 * u D χ d t y * e D d s 1 := by
        rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_eq_single (1 : A)]
        · simp only [u_one, mul_one, e_mul, if_true]
        · exact fun y _ hy => off y hy
        · simp
  exact ⟨compress i j (fun y hy => (e_one_sandwich_u I χ hτ d i j h y hy).1),
    compress j i (fun y hy => (e_one_sandwich_u I χ hτ d i j h y hy).2)⟩

/-- Both adjacent Temperley–Lieb relations in the actual diagram algebra,
with the loop parameter `δ = τ⁻¹`. -/
theorem tlGenerator_adjacent (d : ℕ) (i j : Fin (d+1)) (h : i.val+1=j.val) :
    tlGenerator D τ⁻¹ d i * tlGenerator D τ⁻¹ d j * tlGenerator D τ⁻¹ d i =
      tlGenerator D τ⁻¹ d i ∧
    tlGenerator D τ⁻¹ d j * tlGenerator D τ⁻¹ d i * tlGenerator D τ⁻¹ d j =
      tlGenerator D τ⁻¹ d j := by
  have hne : τ ≠ 0 := by intro z; simp [z] at hτ
  obtain ⟨hl, hr⟩ := e_one_adjacent I χ hτ d i j h
  have scale : τ⁻¹ * τ⁻¹ * τ⁻¹ * τ^2 = τ⁻¹ := by field_simp [hne, pow_two]
  simp only [tlGenerator, smul_mul_smul_comm, hl, hr, smul_smul, scale, and_self]

end TYSemigroups.Diagram.RedSites
