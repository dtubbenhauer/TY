import TYSemigroups.RedDiagramGeneration
import Mathlib.Tactic.FinCases

/-! At five red strands the two free coordinates are the roots after strands
two and four. The row is the target and the column is the source. -/

namespace TYSemigroups.RedClock

open scoped Classical

variable {A k : Type*} [CommGroup A] [Field k]
    (χ : TYBicharacter A k)

private theorem five_clock_one (x a₁ a₂ : A) (b : Path A 2) :
    oddOp χ 2 0 x b ![a₁,a₂] = if b = ![a₁,a₂] then χ.value x a₁ else 0 := by
  classical
  by_cases h : b = ![a₁,a₂]
  · subst b
    simp [oddOp, operator, clock, prefixLabel]
  · simp [oddOp, operator, clock, Matrix.diagonal_apply, h]

private theorem five_shift_two (x a₁ a₂ : A) (b : Path A 2) :
    oddOp χ 2 1 x b ![a₁,a₂] = if b = ![x⁻¹ * a₁,a₂] then 1 else 0 := by
  classical
  have hu : Function.update (![a₁,a₂] : Fin 2 → A) 0 (x⁻¹ * a₁) = ![x⁻¹ * a₁,a₂] := by
    funext i
    fin_cases i <;> rfl
  simp [oddOp, operator, shift, hu]

private theorem five_clock_three (x a₁ a₂ : A) (b : Path A 2) :
    oddOp χ 2 2 x b ![a₁,a₂] = if b = ![a₁,a₂] then χ.value x (a₁⁻¹ * a₂) else 0 := by
  classical
  by_cases h : b = ![a₁,a₂]
  · subst b
    simp [oddOp, operator, clock, prefixLabel]
  · simp [oddOp, operator, clock, Matrix.diagonal_apply, h]

private theorem five_shift_four (x a₁ a₂ : A) (b : Path A 2) :
    oddOp χ 2 3 x b ![a₁,a₂] = if b = ![a₁,x⁻¹ * a₂] then 1 else 0 := by
  classical
  have hu : Function.update (![a₁,a₂] : Fin 2 → A) 1 (x⁻¹ * a₂) = ![a₁,x⁻¹ * a₂] := by
    funext i
    fin_cases i <;> rfl
  change (if b = Function.update (![a₁,a₂] : Fin 2 → A) 1 (x⁻¹ * a₂) then (1 : k) else 0) = _
  rw [hu]

end TYSemigroups.RedClock

namespace TYSemigroups.Diagram.RedSites

open RedBlocks RedClock
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- On five strands the first site weighs the first prefix root. -/
theorem five_first (x a₁ a₂ : A) (b : Path A 2) :
    oddEquiv I χ τ hτ 2 (u D χ 3 0 x) b ![a₁,a₂] =
      if b = ![a₁,a₂] then χ.value x a₁ else 0 := by
  have eq : (oddEquiv I χ τ hτ (1+1)) (u D χ (2*1+1) (0 : Fin (2*1+2)) x) = oddOp χ (1+1) 0 x := oddEquiv_u I χ hτ 1 0 x
  exact (congrArg (fun M : Matrix (Path A 2) (Path A 2) k => M b ![a₁,a₂]) eq).trans
    (five_clock_one χ x a₁ a₂ b)

/-- Site two shifts only the root after two strands. -/
theorem five_second (x a₁ a₂ : A) (b : Path A 2) :
    oddEquiv I χ τ hτ 2 (u D χ 3 1 x) b ![a₁,a₂] =
      if b = ![x⁻¹ * a₁,a₂] then 1 else 0 := by
  have eq : (oddEquiv I χ τ hτ (1+1)) (u D χ (2*1+1) (1 : Fin (2*1+2)) x) = oddOp χ (1+1) 1 x := oddEquiv_u I χ hτ 1 1 x
  exact (congrArg (fun M : Matrix (Path A 2) (Path A 2) k => M b ![a₁,a₂]) eq).trans
    (five_shift_two χ x a₁ a₂ b)

/-- Site three weighs the ratio of the two prefix roots in their paper order. -/
theorem five_third (x a₁ a₂ : A) (b : Path A 2) :
    oddEquiv I χ τ hτ 2 (u D χ 3 2 x) b ![a₁,a₂] =
      if b = ![a₁,a₂] then χ.value x (a₁⁻¹ * a₂) else 0 := by
  have eq : (oddEquiv I χ τ hτ (1+1)) (u D χ (2*1+1) (2 : Fin (2*1+2)) x) = oddOp χ (1+1) 2 x := oddEquiv_u I χ hτ 1 2 x
  exact (congrArg (fun M : Matrix (Path A 2) (Path A 2) k => M b ![a₁,a₂]) eq).trans
    (five_clock_three χ x a₁ a₂ b)

/-- Site four shifts only the root after four strands. -/
theorem five_fourth (x a₁ a₂ : A) (b : Path A 2) :
    oddEquiv I χ τ hτ 2 (u D χ 3 3 x) b ![a₁,a₂] =
      if b = ![a₁,x⁻¹ * a₂] then 1 else 0 := by
  have eq : (oddEquiv I χ τ hτ (1+1)) (u D χ (2*1+1) (3 : Fin (2*1+2)) x) = oddOp χ (1+1) 3 x := oddEquiv_u I χ hτ 1 3 x
  exact (congrArg (fun M : Matrix (Path A 2) (Path A 2) k => M b ![a₁,a₂]) eq).trans
    (five_shift_four χ x a₁ a₂ b)

end TYSemigroups.Diagram.RedSites
