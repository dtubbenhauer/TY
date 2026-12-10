import TYSemigroups.RedDiagramGeneration
import TYSemigroups.ComplexOrderTwoData
import Mathlib.Data.Matrix.Kronecker

/-! # The six-strand splitting paths of Lemma 6F.1

Rows are target paths and columns source paths. The pair of coordinates lists
the roots after two and four red strands, in that order. The final root is fixed
throughout a matrix block. -/

namespace TYSemigroups.Diagram.SixStrandPauli
open ComplexOrderTwo RedClock RedBlocks RedSites
open scoped Kronecker
noncomputable section

/-- One-coordinate Pauli clock in the order `(1,g)`. -/
def Z : Matrix C₂ C₂ ℂ := Matrix.diagonal (bicharacter.value g)

/-- One-coordinate flip: the unique nonzero entry of column `c` is at `g*c`. -/
def X : Matrix C₂ C₂ ℂ := fun r c => if r = g*c then 1 else 0

@[simp] theorem Z_one_one : Z 1 1 = 1 := by simp [Z, TYBicharacter.value]
@[simp] theorem Z_g_g : Z g g = -1 := by simp [Z]

variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    (hτ : (Fintype.card C₂ : ℂ) * τ^2 = 1)
local notation "D" => globalRelations I bicharacter τ

/-- Matrix of the actual placed diagram in the pair-indexed splitting basis. -/
def site (i : Fin 5) (t : C₂) : Matrix (C₂ × C₂) (C₂ × C₂) ℂ :=
  (evenEquiv I bicharacter τ hτ 2 (u D bicharacter 4 i g) t).submatrix
    (finTwoArrowEquiv C₂).symm (finTwoArrowEquiv C₂).symm

private theorem vec_eq {x y z w : C₂} :
    (![x,y] : Fin 2 → C₂) = ![z,w] ↔ x = z ∧ y = w := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem update₀ (x y z : C₂) :
    Function.update (![x,y] : Fin 2 → C₂) 0 z = ![z,y] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem update₁ (x y z : C₂) :
    Function.update (![x,y] : Fin 2 → C₂) 1 z = ![x,z] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem inv_eq (x : C₂) : x⁻¹ = x := by
  rcases ComplexOrderTwo.cases_eq x with rfl | rfl <;> decide

private theorem site_entry (i : Fin 5) (t x y z w : C₂) :
    site I hτ i t (x,y) (z,w) =
      evenOp bicharacter 2 i g t ![x,y] ![z,w] := by
  unfold site
  rw [evenEquiv_u]
  rfl

/-- All five matrices of Lemma 6F.1. The tensor products are mathlib
Kronecker products on the pair of free prefix labels. -/
theorem five_sites (t : C₂) :
    site I hτ 0 t = Z ⊗ₖ (1 : Matrix C₂ C₂ ℂ) ∧
    site I hτ 1 t = X ⊗ₖ (1 : Matrix C₂ C₂ ℂ) ∧
    site I hτ 2 t = Z ⊗ₖ Z ∧
    site I hτ 3 t = (1 : Matrix C₂ C₂ ℂ) ⊗ₖ X ∧
    site I hτ 4 t = bicharacter.value g t • ((1 : Matrix C₂ C₂ ℂ) ⊗ₖ Z) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨x,y⟩ ⟨z,w⟩ <;>
    rw [site_entry] <;>
    simp only [evenOp, operator, show (3 : Fin 5).val = 3 by rfl,
      show (4 : Fin 5).val = 4 by rfl, show (2 : Fin 5).val = 2 by rfl] <;>
    norm_num <;>
    simp [evenOp, operator, clock, shift, prefixLabel, Matrix.diagonal_apply, Z, X,
      Matrix.one_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      update₀, update₁, inv_eq, vec_eq, TYBicharacter.value_mul_right,
      Fin.isValue, mul_comm] <;> split_ifs <;> simp_all [mul_comm]

end
end TYSemigroups.Diagram.SixStrandPauli
