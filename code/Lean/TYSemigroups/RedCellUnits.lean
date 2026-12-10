import TYSemigroups.EndBlockCoordinates

/-! The actual fixed-comb matrix units and their multiplication in (6D.2). -/
namespace TYSemigroups.Diagram.RedCells

open CategoryTheory
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

/-- The cell basis element with target (row) μ and source (column) λ. -/
noncomputable def matrixUnit (W : Word S) (t : Option S) (μ ℓ : (fixedComb D).Index W t) :
    End (Object.mk (R := D) W) := fixedPairMap I χ τ W W ⟨t,ℓ,μ⟩

/-- Under the fixed-comb isomorphism the tree pair is supported only at its root. -/
theorem allBlocks_matrixUnit (W : Word S) (t : Option S) (μ ℓ : (fixedComb D).Index W t) :
    RedBlocks.allBlocks I χ τ hτ W (matrixUnit I χ τ W t μ ℓ) =
      Pi.single t (Matrix.stdBasisMatrix μ ℓ 1) := by
  classical
  funext s
  by_cases h : s = t
  · subst s
    rw [Pi.single_eq_same]
    ext i j
    rw [matrixUnit, RedBlocks.allBlocks_matrixUnit]
    by_cases hi : i = μ <;> by_cases hj : j = ℓ <;>
      simp [Matrix.stdBasisMatrix, hi, hj, Ne.symm, and_comm]
  · rw [Pi.single_eq_of_ne h]
    ext i j
    rw [matrixUnit, RedBlocks.allBlocks_matrixUnit]
    exact if_neg (fun he => h (congrArg Sigma.fst he))

/-- Common root in (6D.2). The right factor acts first. -/
theorem matrixUnit_mul_same (W : Word S) (t : Option S) (μ ℓ ν κ : (fixedComb D).Index W t) :
    matrixUnit I χ τ W t μ ℓ * matrixUnit I χ τ W t ν κ =
      if ℓ = ν then matrixUnit I χ τ W t μ κ else 0 := by
  change compQ D (compQ D ((fixedComb D).P κ) ((fixedComb D).J ν))
    (compQ D ((fixedComb D).P ℓ) ((fixedComb D).J μ)) = _
  rw [compQ_assoc, ← compQ_assoc D ((fixedComb D).J ν)]
  by_cases he : ℓ = ν
  · subst ν
    rw [(fixedComb D).cancel, compQ_id_left, if_pos rfl]
    rfl
  · rw [(fixedComb D).off ν ℓ (Ne.symm he), if_neg he]
    simp

/-- Distinct roots in (6D.2). Orthogonality kills the middle of the diagram. -/
theorem matrixUnit_mul_other (W : Word S) {t s : Option S} (h : t ≠ s)
    (μ ℓ : (fixedComb D).Index W t) (ν κ : (fixedComb D).Index W s) :
    matrixUnit I χ τ W t μ ℓ * matrixUnit I χ τ W s ν κ = 0 := by
  change compQ D (compQ D ((fixedComb D).P κ) ((fixedComb D).J ν))
    (compQ D ((fixedComb D).P ℓ) ((fixedComb D).J μ)) = _
  rw [compQ_assoc, ← compQ_assoc D ((fixedComb D).J ν), (fixedComb D).other ν ℓ h.symm]
  simp

end TYSemigroups.Diagram.RedCells
