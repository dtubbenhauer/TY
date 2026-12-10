import TYSemigroups.EndBlockCoordinates
import TYSemigroups.RealizeBlock

/-! One-strand Homs, their tree bases, and the matrix of postcomposition. -/
namespace TYSemigroups.Diagram.RedCells

open CategoryTheory
open scoped Classical
noncomputable section

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- The actual splitting Hom, with its endomorphism action by postcomposition. -/
abbrev Column (W : Word S) (t : Option S) :=
  Object.mk (R := R) (.one t) ⟶ Object.mk (R := R) W

theorem column_smul (W : Word S) (t : Option S) (f : End (Object.mk (R := R) W))
    (v : Column R W t) : f • v = compQ R v f := rfl

variable [Fintype S] (I) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "C" => fixedComb D
attribute [local instance] CombFamily.finiteIndex

/-- Take the coefficients of a splitting diagram in the column at its source root. -/
def columnCoordinates (W : Word S) (t : Option S) :
    Column D W t ≃ₗ[k] ((fixedComb D).Index W t → k) :=
  LinearEquiv.ofBijective (strandColumn I χ hτ W t) ⟨strandColumn_injective I χ hτ W t, by
    intro v
    let e := Finsupp.linearEquivFunOnFinite k k ((fixedComb D).Index W t)
    refine ⟨realizeBlock I χ hτ W t (e.symm v), ?_⟩
    exact (strandColumn_realize I χ hτ W t _).trans (e.apply_symm_apply v)⟩

@[simp] theorem columnCoordinates_J (W : Word S) (t : Option S) (i : (C).Index W t) :
    columnCoordinates I χ τ hτ W t ((C).J i) = Pi.basisFun k _ i :=
  strandColumn_inclusion I χ hτ W t i

/-- The basis consists of the individual splitting combs. -/
def splitBasis (W : Word S) (t : Option S) : Basis ((C).Index W t) k (Column D W t) :=
  (Pi.basisFun k _).map (columnCoordinates I χ τ hτ W t).symm

@[simp] theorem splitBasis_apply (W : Word S) (t : Option S) (i : (C).Index W t) :
    splitBasis I χ τ hτ W t i = (C).J i := by
  apply (columnCoordinates I χ τ hτ W t).injective
  rw [splitBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, columnCoordinates_J]

private def fusePairs (W : Word S) (t : Option S) : (C).Index W t ≃ FixedPairs I χ τ W (.one t) where
  toFun i := ⟨t,i,(C).strand t⟩
  invFun p := by
    obtain ⟨s, i, j⟩ := p
    change FusionProjection I (.of t) s at j
    cases j
    exact i
  left_inv i := rfl
  right_inv p := by
    obtain ⟨s,i,j⟩ := p
    change FusionProjection I (.of t) s at j
    cases j
    rfl

/-- Dually, the projection trees form the fusion basis. -/
def fuseBasis (W : Word S) (t : Option S) : Basis ((C).Index W t) k (Hom D W (.one t)) :=
  (fixedTreeBasis I χ τ hτ W (.one t)).reindex (fusePairs I χ τ W t).symm

@[simp] theorem fuseBasis_apply (W : Word S) (t : Option S) (i : (C).Index W t) :
    fuseBasis I χ τ hτ W t i = (C).P i := by
  rw [fuseBasis,Basis.reindex_apply,fixedTreeBasis_apply]
  change compQ D ((C).P i) ((C).J ((C).strand t)) = _
  rw [(C).strand_J,compQ_id_right]

/-- The matrix of the action on a splitting column is exactly the root block of the diagram. -/
theorem columnCoordinates_smul (W : Word S) (t : Option S) (f : End (Object.mk (R := D) W))
    (v : Column D W t) :
    columnCoordinates I χ τ hτ W t (f • v) =
      (RedBlocks.allBlocks I χ τ hτ W f t).mulVec (columnCoordinates I χ τ hτ W t v) := by
  classical
  change strandColumn I χ hτ W t (compQ D v f) =
    (LinearMap.toMatrix' (fixedTreeEvaluation I χ τ hτ W W f t)).mulVec _
  rw [strandColumn_post, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  all_goals rfl

/-- A matrix unit sends its source column to its target column and kills the other columns. -/
theorem pair_smul_J (W : Word S) (t : Option S) (i j l : (C).Index W t) :
    compQ D ((C).J l) (fixedPairMap I χ τ W W ⟨t,i,j⟩) =
      if l = i then (C).J j else 0 := by
  change compQ D ((C).J l) (compQ D ((C).P i) ((C).J j)) = _
  rw [← compQ_assoc]
  by_cases h : l = i
  · subst l
    simp [(C).cancel]
  · simp [(C).off l i h,h]

theorem pair_smul_J_other (W : Word S) {s t : Option S} (h : s ≠ t)
    (i j : (C).Index W t) (l : (C).Index W s) :
    compQ D ((C).J l) (fixedPairMap I χ τ W W ⟨t,i,j⟩) = 0 := by
  change compQ D ((C).J l) (compQ D ((C).P i) ((C).J j)) = 0
  rw [← compQ_assoc, (C).other l i h]
  simp

/-- The unique incoming copy of a singleton is the trivial tree. -/
theorem singleton_index (t : Option S) (i : (C).Index (.one t) t) : i = (C).strand t := by
  change FusionProjection I (.of t) t at i
  cases i
  rfl

include hτ in
/-- The scalar endomorphisms exhaust the endomorphism ring of each strand. -/
def rootEndEquiv (t : Option S) : End (Object.mk (R := D) (.one t)) ≃ₐ[k] k := by
  let E := End (Object.mk (R := D) (.one t))
  let F : k →ₐ[k] E := Algebra.ofId k E
  have coeff (c : k) : rootScalar I χ τ hτ t (F c) = c := by
    change rootScalar I χ τ hτ t (algebraMap k E c) = c
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    change c * rootScalar I χ τ hτ t (ofRaw D (Raw.id (.one t))) = c
    simp
  refine (AlgEquiv.ofBijective F ⟨fun _ _ h => ?_, fun f => ?_⟩).symm
  · simpa only [coeff] using congrArg (rootScalar I χ τ hτ t) h
  · let B := splitBasis I χ τ hτ (.one t) t
    refine ⟨∑ j, B.repr f j, ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (B.sum_repr f)
    apply Finset.sum_congr rfl
    intro j _
    rw [show B j = ofRaw D (Raw.id (.one t)) from
      (splitBasis_apply I χ τ hτ _ _ j).trans (by rw [singleton_index I χ τ t j, (C).strand_J])]
    exact Algebra.algebraMap_eq_smul_one _

/-- The inverse of the root algebra isomorphism sends a scalar to that multiple of the strand. -/
@[simp] theorem rootEndEquiv_symm_apply (t : Option S) (c : k) :
    (rootEndEquiv I χ τ hτ t).symm c = c • ofRaw D (Raw.id (.one t)) :=
  Algebra.algebraMap_eq_smul_one (A := End (Object.mk (R := D) (.one t))) c

include hτ in
/-- The splitting column dimension counts its actual combs at the given root. -/
theorem column_finrank (W : Word S) (t : Option S) :
    Module.finrank k (Column D W t) = Fintype.card ((C).Index W t) := by
  exact Module.finrank_eq_card_basis (splitBasis I χ τ hτ W t)

end
end TYSemigroups.Diagram.RedCells
