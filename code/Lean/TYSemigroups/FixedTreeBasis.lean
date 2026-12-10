import TYSemigroups.FixedTreeCoordinates

/-! # The tree-pair basis on nonempty words (Theorem 5D.3) -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

include hτ in
private theorem fixedPairSpan (U V : Word S) :
    Submodule.span k (Set.range (fixedPairMap I χ τ U V)) = ⊤ :=
  (fixedSpan_eq_pairSpan I χ τ U V).trans (fixedComb_spans I χ hτ U V)

/-- The basis of Theorem 5D.3 on nonempty words in the presented category. -/
noncomputable def fixedTreeBasis (U V : Word S) :
    Basis (FixedPairs I χ τ U V) k (Hom D U V) :=
  TreeBasis.basis (fixedPairImages I χ τ hτ U V) (fixedPairSpan I χ τ hτ U V)

@[simp] theorem fixedTreeBasis_apply (U V : Word S) (p : FixedPairs I χ τ U V) :
    fixedTreeBasis I χ τ hτ U V p = fixedPairMap I χ τ U V p :=
  TreeBasis.basis_apply _ _ _

include hτ in
/-- Dimension formula (5D.4) for the actual quotient on nonempty words. -/
theorem fixedTreeDimension (U V : Word S) :
    Module.finrank k (Hom D U V) =
      ∑ a, Fintype.card ((fixedComb D).Index U a) * Fintype.card ((fixedComb D).Index V a) :=
  TreeBasis.finrank_eq_sum (fixedPairImages I χ τ hτ U V) (fixedPairSpan I χ τ hτ U V)

/-- All degree-preserving linear maps lift uniquely to presented diagrams. -/
theorem fixedTreeEvaluation_bijective (U V : Word S) :
    Function.Bijective (fixedTreeEvaluation I χ τ hτ U V) :=
  (TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).symm.bijective.comp
    (TreeBasis.evaluation_bijective (fixedPairImages I χ τ hτ U V) (fixedPairSpan I χ τ hτ U V))

end TYSemigroups.Diagram
