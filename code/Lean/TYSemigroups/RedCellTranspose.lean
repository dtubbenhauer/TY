import TYSemigroups.RedCellPairs

/-! # The cellular anti-involution in Remark 6D.3

Transpose every fixed-root matrix. Its pullback to the presented endomorphism
algebra exchanges the two trees of every actual cell basis element. -/

namespace TYSemigroups.Diagram.RedCells
open CategoryTheory
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1) (W : Word S)
local notation "D" => globalRelations I χ τ
local notation "B" => End (Object.mk (R := D) W)
local notation "E" => RedBlocks.allBlocks I χ τ hτ W
attribute [local instance] CombFamily.finiteIndex

/-- Linear transposition of the two trees, extended to every diagram coupon. -/
noncomputable def treeTranspose : B →ₗ[k] B where
  toFun f := (E).symm (fun t => (E f t).transpose)
  map_add' f g := by
    apply (E).injective
    ext t r c
    simp
  map_smul' r f := by
    apply (E).injective
    ext t x y
    simp

theorem treeTranspose_mul (f g : B) :
    treeTranspose I χ hτ W (f*g) = treeTranspose I χ hτ W g * treeTranspose I χ hτ W f := by
  apply (E).injective
  change E ((E).symm _) = E ((E).symm _ * (E).symm _)
  simp only [AlgEquiv.apply_symm_apply, map_mul]
  funext t
  exact Matrix.transpose_mul _ _

theorem treeTranspose_involutive : Function.Involutive (treeTranspose I χ hτ W) := by
  intro f
  apply (E).injective
  change E ((E).symm (fun t => (E ((E).symm _) t).transpose)) = E f
  simp

theorem treeTranspose_matrixUnit (t : Option S) (μ ℓ : (fixedComb D).Index W t) :
    treeTranspose I χ hτ W (matrixUnit I χ τ W t μ ℓ) = matrixUnit I χ τ W t ℓ μ := by
  apply (E).injective
  change E ((E).symm _) = _
  simp only [AlgEquiv.apply_symm_apply, allBlocks_matrixUnit]
  funext s
  by_cases h : s = t
  · subst s
    simp only [Pi.single_eq_same]
    ext x y
    simp [Matrix.stdBasisMatrix, and_comm]
  · simp [Pi.single_eq_of_ne h]

end TYSemigroups.Diagram.RedCells
