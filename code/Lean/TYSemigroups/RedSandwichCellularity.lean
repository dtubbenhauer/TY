import TYSemigroups.RedCellFactorization
import TYSemigroups.RedCellPairs
import TYSemigroups.RedCellRoots

/-! Proposition 6D.1. In the antichain case neither triangular action has
higher terms. Both actions and the tensor factorization below use the
diagram endomorphism algebra and its actual splitting and fusion spaces. -/

namespace TYSemigroups.Diagram.RedCells
open CategoryTheory
open scoped TensorProduct Classical
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

/-- The only basis element of the coefficient algebra at a root is its identity strand. -/
noncomputable def cellScalarBasis (t : Option S) : Basis Unit k (End (Object.mk (R := D) (.one t))) :=
  (Basis.singleton Unit k).map (rootEndEquiv I χ τ hτ t).symm.toLinearEquiv

@[simp] theorem cellScalarBasis_apply (t : Option S) (i : Unit) :
    cellScalarBasis I χ τ hτ t i = 1 := by
  simp [cellScalarBasis]
  rfl

variable (W : Word S)
local notation "B" => End (Object.mk (R := D) W)

/-- Sandwich cell axioms specialized to the root datum of the paper.
The order, basis and structure coefficients are specified, as is the
bimodule isomorphism on the two Hom factors. -/
structure TreePairCellularity : Prop where
  antichain (s t : Root D W) : s ≤ t ↔ s = t
  basis_element (t : Root D W) (μ ℓ : (fixedComb D).Index W t.1) :
    cellBasis I χ τ hτ W ⟨t,μ,ℓ⟩ = matrixUnit I χ τ W t.1 μ ℓ
  root_scalar (t : Root D W) (i : Unit) : cellScalarBasis I χ τ hτ t.1 i = 1
  same_root (t : Root D W) (μ ℓ ν κ : (fixedComb D).Index W t.1) :
    matrixUnit I χ τ W t.1 μ ℓ * matrixUnit I χ τ W t.1 ν κ =
      if ℓ = ν then matrixUnit I χ τ W t.1 μ κ else 0
  distinct_roots (s t : Root D W) (different : s ≠ t)
      (μ ℓ : (fixedComb D).Index W s.1) (ν κ : (fixedComb D).Index W t.1) :
    matrixUnit I χ τ W s.1 μ ℓ * matrixUnit I χ τ W t.1 ν κ = 0
  left_action (f : B) (t : Root D W) (μ ℓ : (fixedComb D).Index W t.1) :
    f * matrixUnit I χ τ W t.1 μ ℓ =
      ∑ η, RedBlocks.allBlocks I χ τ hτ W f t.1 η μ • matrixUnit I χ τ W t.1 η ℓ
  right_action (f : B) (t : Root D W) (μ ℓ : (fixedComb D).Index W t.1) :
    matrixUnit I χ τ W t.1 μ ℓ * f =
      ∑ κ, RedBlocks.allBlocks I χ τ hτ W f t.1 ℓ κ • matrixUnit I χ τ W t.1 μ κ
  gluing (t : Root D W) (i : Hom D (.one t.1) W) (p : Hom D W (.one t.1)) :
    (cellFactorization I χ τ hτ W t.1 (i ⊗ₜ[k] p) : B) = compQ D p i
  left_equivariant (t : Root D W) (f : B) (v : Hom D (.one t.1) W ⊗[k] Hom D W (.one t.1)) :
    (cellFactorization I χ τ hτ W t.1 (TensorProduct.map ((compQ (U := .one t.1) D).flip f)
      LinearMap.id v) : B) = f * (cellFactorization I χ τ hτ W t.1 v : B)
  right_equivariant (t : Root D W) (f : B) (v : Hom D (.one t.1) W ⊗[k] Hom D W (.one t.1)) :
    (cellFactorization I χ τ hτ W t.1 (TensorProduct.map LinearMap.id (compQ (W := .one t.1) D f)
      v) : B) = (cellFactorization I χ τ hτ W t.1 v : B) * f
  cells (p q : FixedPairs I χ τ W W) : JEquivalent I χ τ hτ W p q ↔ p.1 = q.1

/-- The actual fixed tree pairs are a sandwich cellular basis in every nonempty word. -/
theorem treePairCellularity : TreePairCellularity I χ τ hτ W where
  antichain := root_le_iff D
  basis_element := cellBasis_apply I χ τ hτ W
  root_scalar t := cellScalarBasis_apply I χ τ hτ t.1
  same_root t := matrixUnit_mul_same I χ τ W t.1
  distinct_roots _ _ h := matrixUnit_mul_other I χ τ W (fun e => h (Subtype.ext e))
  left_action f t := mul_matrixUnit I χ τ hτ W f t.1
  right_action f t := matrixUnit_mul I χ τ hτ W f t.1
  gluing t := cellFactorization_tmul I χ τ hτ W t.1
  left_equivariant t := cellFactorization_left I χ τ hτ W t.1
  right_equivariant t := cellFactorization_right I χ τ hτ W t.1
  cells := jEquivalent_iff_root I χ τ hτ W

/-- Proposition 6D.1 on Bₙ for every n ≥ 1, including the one-strand algebra. -/
theorem redPower_sandwichCellular (n : ℕ) (hn : 0 < n) :
    TreePairCellularity I χ τ hτ (Word.redPower n hn) :=
  treePairCellularity I χ τ hτ _

end TYSemigroups.Diagram.RedCells
