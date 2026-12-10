import TYSemigroups.Examples.ComplexCyclicFourier
import TYSemigroups.RedPowerPresentation
import TYSemigroups.ThreeRedAlgebra
import Mathlib.LinearAlgebra.Basis.SMul

/-! Example 6B.7. The clock is the first Fourier coupon at g; the positive
cyclic shift is the second coupon at g², so that its output at a is ga. -/
namespace TYSemigroups.Examples.ComplexCyclic
open Diagram Diagram.RedSites Diagram.ThreeRedTrees
noncomputable section

variable {τ : ℂ}
local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J χ₃ τ
local notation "Z" => u D χ₃ 1 0 g₃
local notation "X" => u D χ₃ 1 1 (g₃^2)
local notation "E" => endThreeEquiv J χ₃

private theorem left_action (r a : C₃) :
    compQ D (IL D a) (u D χ₃ 1 0 r) = χ₃.value r a • IL D a := by
  rw [show (0:Fin 2) = (0:Fin 1).castSucc by rfl, u_castSucc]
  exact IL_left_fourier J χ₃ r a

private theorem right_action (h : (Fintype.card C₃ : ℂ)*τ^2=1) (r a : C₃) :
    compQ D (IL D a) (u D χ₃ 1 1 r) = IL D (r⁻¹*a) := by
  rw [show (1:Fin 2) = Fin.last 1 by rfl, u_last]
  exact IL_right_fourier J χ₃ h r a

/-- The two initial coupons of Example 6B.7 act on the displayed input g. -/
theorem C3_coupons (h : (Fintype.card C₃ : ℂ)*τ^2=1) :
    compQ D (IL D g₃) Z = ζ • IL D g₃ ∧
    compQ D (IL D g₃) (u D χ₃ 1 1 g₃) = IL D 1 := by
  rw [left_action, χ₃_generator, right_action h, inv_mul_cancel]
  exact ⟨rfl,rfl⟩

private theorem Z_entry (h : (Fintype.card C₃ : ℂ)*τ^2=1) (a b : C₃) :
    E h Z a b = if b=a then χ₃.value g₃ b else 0 := by
  change redScalar J χ₃ h (compQ D (IL D b) (compQ D Z (PL D a))) = _
  have assoc := (compQ_assoc D (IL D b) Z (PL D a)).symm
  have act := congrArg (fun f => compQ D f (PL D a)) (left_action (τ := τ) g₃ b)
  have eq := congrArg (redScalar J χ₃ h) (assoc.trans act)
  apply eq.trans
  simp only [map_smul, LinearMap.smul_apply, cancelL]
  split_ifs <;> simp [redScalar_identity]

private theorem X_entry (h : (Fintype.card C₃ : ℂ)*τ^2=1) (a b : C₃) :
    E h X a b = if g₃*b=a then 1 else 0 := by
  change redScalar J χ₃ h (compQ D (IL D b) (compQ D X (PL D a))) = _
  have assoc := (compQ_assoc D (IL D b) X (PL D a)).symm
  have act := congrArg (fun f => compQ D f (PL D a)) (right_action h (g₃^2) b)
  have eq := congrArg (redScalar J χ₃ h) (assoc.trans act)
  apply eq.trans
  simp only [show (g₃^2)⁻¹ = g₃ by decide, cancelL]
  split_ifs <;> simp [redScalar_identity]

theorem C3_clock_matrix (h : (Fintype.card C₃ : ℂ)*τ^2=1) :
    (E h Z).submatrix order₃ order₃ = !![1,0,0; 0,ζ,0; 0,0,ζ^2] := by
  have he : χ₃.value g₃ 1 = 1 := by simp [TYBicharacter.value]
  have hg : χ₃.value g₃ (g₃^2) = ζ^2 := by simpa using χ₃_powers 1 2
  ext i j
  rw [Matrix.submatrix_apply, Z_entry h]
  fin_cases i <;> fin_cases j <;> first | exact he | exact χ₃_generator | exact hg | rfl

theorem C3_shift_matrix (h : (Fintype.card C₃ : ℂ)*τ^2=1) :
    (E h X).submatrix order₃ order₃ = !![0,0,1; 1,0,0; 0,1,0] := by
  ext i j
  rw [Matrix.submatrix_apply, X_entry h]
  fin_cases i <;> fin_cases j <;> rfl

private theorem site_pow (i : Fin 2) (a : C₃) (n : ℕ) :
    (u D χ₃ 1 i a)^n = u D χ₃ 1 i (a^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, u_mul, pow_succ]

theorem C3_orders : Z^3 = 1 ∧ X^3=1 := by
  rw [site_pow, site_pow, show g₃^3 = 1 by decide, show (g₃^2)^3 = 1 by decide, u_one, u_one]
  exact ⟨rfl,rfl⟩

/-- Convert the paper's (positive-shift exponent, clock exponent) to site labels. -/
private def exponentPair : (Fin 3 × Fin 3) ≃ (Fin 2 → C₃) where
  toFun p := ![order₃ p.2, (order₃ p.1)⁻¹]
  invFun f := (order₃.symm ((f 1)⁻¹), order₃.symm (f 0))
  left_inv := by rintro ⟨j,k⟩; simp
  right_inv := by intro f; ext i; fin_cases i <;> simp

/-- The nine actual coupons in X-before-Z multiplication order. The change
from the standard ordered basis is a reindexing and nonzero diagonal rescaling. -/
def C3_pauliBasis (h : (Fintype.card C₃ : ℂ)*τ^2=1) : Basis (Fin 3 × Fin 3) ℂ (B D 1) :=
  ((orderedBasis J χ₃ h 1).reindex exponentPair.symm).unitsSMul
    (fun p => χ₃.pairing (order₃ p.2) (order₃ p.1)⁻¹)

theorem C3_pauliBasis_apply (h : (Fintype.card C₃ : ℂ)*τ^2=1) (j k : Fin 3) :
    C3_pauliBasis h (j,k) = X^j.val * Z^k.val := by
  have labels : exponentPair (j,k) = ![order₃ k,(order₃ j)⁻¹] := rfl
  rw [C3_pauliBasis, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, labels,
    orderedBasis_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Units.smul_def]
  change χ₃.value (order₃ k) (order₃ j)⁻¹ •
      (u D χ₃ 1 0 (order₃ k) * u D χ₃ 1 1 (order₃ j)⁻¹) = _
  have hn : χ₃.value (order₃ k) (order₃ j)⁻¹ ≠ 0 := Units.ne_zero _
  rw [u_adjacent J χ₃ h 1 0 1 rfl, smul_smul, mul_inv_cancel₀ hn, one_smul,
    site_pow, site_pow, order₃_power, order₃_power, show g₃^2 = g₃⁻¹ by decide, inv_pow]

theorem C3_identity_projector :
    e D 1 0 1 = (3:ℂ)⁻¹ • (1 + Z + Z^2) := by
  have hτ : (Fintype.card C₃ : ℂ) * (τ₃ 1)^2 = 1 := norm₃ 1 (by norm_num)
  rw [fourier_inversion D χ₃ hτ, card₃]
  change _ = (3:ℂ)⁻¹ • _
  congr 1
  simp only [TYBicharacter.value, map_one, Units.val_one, inv_one, one_smul]
  rw [show ∑ x : C₃, u D χ₃ 1 0 x = u D χ₃ 1 0 1 + u D χ₃ 1 0 g₃ + u D χ₃ 1 0 (g₃^2) from
    Fin.sum_univ_three (fun i : Fin 3 => u D χ₃ 1 0 (order₃ i))]
  rw [u_one, site_pow]

theorem C3_moving_matrixUnit (h : (Fintype.card C₃ : ℂ)*τ^2=1) :
    (matrixUnit J χ₃ g₃ 1 : B D 1) = X * e D 1 0 1 := by
  change compQ D (PL D 1) (IL D g₃) = compQ D (e D 1 0 1) X
  rw [show (0 : Fin 2) = (0:Fin 1).castSucc by rfl, e_castSucc]
  change _ = compQ D (tensorQ D (binaryProjector D 1) (ofRaw D (Raw.id red))) X
  rw [← left_pair_projector]
  have move := right_action h (g₃^2) 1
  rw [show (g₃^2)⁻¹ * 1 = g₃ by decide] at move
  have assoc := compQ_assoc D (PL D 1) (IL D 1) X
  exact (assoc.trans (congrArg (compQ D (PL D 1)) move)).symm

/-- The elementary matrix moving e to g is the three displayed ordered coupons. -/
theorem C3_matrixUnit_expansion (h : (Fintype.card C₃ : ℂ)*τ^2=1) :
    (matrixUnit J χ₃ g₃ 1 : B D 1) = (3:ℂ)⁻¹ • (X + X*Z + X*Z^2) := by
  rw [C3_moving_matrixUnit h, C3_identity_projector, mul_smul_comm, mul_add, mul_add, mul_one]

end
end TYSemigroups.Examples.ComplexCyclic
