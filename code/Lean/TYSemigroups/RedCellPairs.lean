import TYSemigroups.RedCellUnits

/-! Multiplication by full diagrams in the tree-pair basis. The column is
passive on the left, and the row on the right. Two-sided reachability uses
nonzero coefficients in this basis. -/
namespace TYSemigroups.Diagram.RedCells

open CategoryTheory
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

private theorem matrix_mul_single {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (μ ℓ : ι) :
    M * Matrix.stdBasisMatrix μ ℓ 1 = ∑ i, M i μ • Matrix.stdBasisMatrix i ℓ 1 := by
  ext i j
  by_cases h : j = ℓ
  · subst j
    rw [Matrix.StdBasisMatrix.mul_right_apply_same]
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasisMatrix]
  · rw [Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasisMatrix, Ne.symm h]

private theorem single_mul_matrix {ι : Type*} [Fintype ι] (M : Matrix ι ι k) (μ ℓ : ι) :
    Matrix.stdBasisMatrix μ ℓ 1 * M = ∑ j, M ℓ j • Matrix.stdBasisMatrix μ j 1 := by
  ext i j
  by_cases h : i = μ
  · subst i
    rw [Matrix.StdBasisMatrix.mul_left_apply_same]
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasisMatrix]
  · rw [Matrix.StdBasisMatrix.mul_left_apply_of_ne _ _ _ _ _ h _]
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasisMatrix, Ne.symm h]

/-- Left multiplication acts on the row and has coefficients independent of the column. -/
theorem mul_matrixUnit (W : Word S) (f : End (Object.mk (R := D) W)) (t : Option S)
    (μ ℓ : (fixedComb D).Index W t) :
    f * matrixUnit I χ τ W t μ ℓ = ∑ η, RedBlocks.allBlocks I χ τ hτ W f t η μ •
      matrixUnit I χ τ W t η ℓ := by
  apply (RedBlocks.allBlocks I χ τ hτ W).injective
  rw [map_mul, map_sum]
  simp only [map_smul, allBlocks_matrixUnit]
  funext s
  by_cases hs : s = t
  · subst s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same]
    exact matrix_mul_single _ _ _
  · simp [Finset.sum_apply, Pi.single_eq_of_ne hs]

/-- Right multiplication acts on the column and has coefficients independent of the row. -/
theorem matrixUnit_mul (W : Word S) (f : End (Object.mk (R := D) W)) (t : Option S)
    (μ ℓ : (fixedComb D).Index W t) :
    matrixUnit I χ τ W t μ ℓ * f = ∑ κ, RedBlocks.allBlocks I χ τ hτ W f t ℓ κ •
      matrixUnit I χ τ W t μ κ := by
  apply (RedBlocks.allBlocks I χ τ hτ W).injective
  rw [map_mul, map_sum]
  simp only [map_smul, allBlocks_matrixUnit]
  funext s
  by_cases hs : s = t
  · subst s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same]
    exact single_mul_matrix _ _ _
  · simp [Finset.sum_apply, Pi.single_eq_of_ne hs]

/-- A basis element q is reachable from p when q occurs with nonzero coefficient
after multiplying p by an arbitrary algebra element on each side. -/
def TwoSidedReaches (W : Word S) (p q : FixedPairs I χ τ W W) : Prop :=
  ∃ f g : End (Object.mk (R := D) W),
    (fixedTreeBasis I χ τ hτ W W).repr (f * matrixUnit I χ τ W p.1 p.2.2 p.2.1 * g) q ≠ 0

/-- Mutual reachability in the two-sided multiplication preorder of the cell basis. -/
def JEquivalent (W : Word S) (p q : FixedPairs I χ τ W W) : Prop :=
  TwoSidedReaches I χ τ hτ W p q ∧ TwoSidedReaches I χ τ hτ W q p

/-- The coordinate at a tree-pair basis vector is the corresponding matrix entry. -/
theorem repr_eq_entry (W : Word S) (f : End (Object.mk (R := D) W))
    (q : FixedPairs I χ τ W W) :
    (fixedTreeBasis I χ τ hτ W W).repr f q =
      RedBlocks.allBlocks I χ τ hτ W f q.1 q.2.2 q.2.1 := by
  let b := fixedTreeBasis I χ τ hτ W W
  have hc : b.repr.toLinearMap = (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap.comp
      (fixedCoefficients I χ τ hτ W W) := by
    apply b.ext
    intro p
    apply Finsupp.ext
    intro i
    change b.repr (b p) i = fixedCoefficients I χ τ hτ W W (b p) i
    rw [Basis.repr_self]
    change Finsupp.single p (1 : k) i = fixedCoefficients I χ τ hτ W W (fixedTreeBasis I χ τ hτ W W p) i
    rw [fixedTreeBasis_apply, TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ W W)]
    simp [Finsupp.single_apply, eq_comm]
  change b.repr.toLinearMap f q = _
  rw [hc, RedBlocks.allBlocks_entry]
  rfl

/-- Same-root tree pairs are connected by a single exact sandwich. -/
theorem sandwich_same (W : Word S) (t : Option S) (μ ℓ ν κ : (fixedComb D).Index W t) :
    matrixUnit I χ τ W t ν μ * matrixUnit I χ τ W t μ ℓ * matrixUnit I χ τ W t ℓ κ =
      matrixUnit I χ τ W t ν κ := by
  rw [matrixUnit_mul_same, if_pos rfl, matrixUnit_mul_same, if_pos rfl]

/-- Two-sided reachability is precisely equality of the two ambient roots. -/
theorem reaches_iff_root (W : Word S) (p q : FixedPairs I χ τ W W) :
    TwoSidedReaches I χ τ hτ W p q ↔ p.1 = q.1 := by
  rcases p with ⟨s, ℓ, μ⟩
  rcases q with ⟨t, κ, ν⟩
  constructor
  · rintro ⟨f,g,h⟩
    by_contra hst
    apply h
    rw [repr_eq_entry, map_mul, map_mul, allBlocks_matrixUnit]
    simp [Pi.single_eq_of_ne (Ne.symm hst)]
  · intro h
    change s = t at h
    subst t
    refine ⟨matrixUnit I χ τ W s ν μ, matrixUnit I χ τ W s ℓ κ, ?_⟩
    change (fixedTreeBasis I χ τ hτ W W).repr (_ * matrixUnit I χ τ W s μ ℓ * _) _ ≠ 0
    rw [sandwich_same]
    change (fixedTreeBasis I χ τ hτ W W).repr (fixedPairMap I χ τ W W ⟨s,κ,ν⟩) ⟨s,κ,ν⟩ ≠ 0
    rw [← fixedTreeBasis_apply I χ τ hτ W W, Basis.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero

/-- Allowing any finite number of two-sided multiplication steps gives the same
preorder. Every pair at one root is already connected by a single sandwich. -/
theorem reaches_chain_iff_root (W : Word S) (p q : FixedPairs I χ τ W W) :
    Relation.ReflTransGen (TwoSidedReaches I χ τ hτ W) p q ↔ p.1 = q.1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans ((reaches_iff_root I χ τ hτ W _ _).mp hs)
  · intro h
    exact Relation.ReflTransGen.single ((reaches_iff_root I χ τ hτ W p q).mpr h)

/-- The J-cells of the sandwich basis are the occurring root blocks. -/
theorem jEquivalent_iff_root (W : Word S) (p q : FixedPairs I χ τ W W) :
    JEquivalent I χ τ hτ W p q ↔ p.1 = q.1 := by
  rw [JEquivalent, reaches_iff_root, reaches_iff_root]
  exact ⟨And.left, fun h => ⟨h,h.symm⟩⟩

end TYSemigroups.Diagram.RedCells
