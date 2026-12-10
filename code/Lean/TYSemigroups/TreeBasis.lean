import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Evaluation on tree pairs (the linear algebra in Theorem 5D.3)

For words `u,v`, let `U t` and `V t` index their chosen labellings with
root `t`. A target morphism has one scalar entry for each same-root pair
`(λ, µ)`, with source copy `λ` and target copy `µ`. The image of a tree
pair under evaluation should have exactly one nonzero entry.

The results below take a linear evaluation and its values on the specified
family as input. The hypothesis that the family spans the *source* Hom-space
is separate: in the diagram category this needs Proposition 5D.1.
-/

namespace TYSemigroups.TreeBasis

open scoped BigOperators

/-- A source and target copy of the same root, in that order. -/
abbrev Pair {L : Type*} (U V : L → Type*) := Σ t, U t × V t

/-- Degree-preserving maps between the multiplicity spaces of two split objects. -/
abbrev BlockHom (k : Type*) [Field k] {L : Type*} (U V : L → Type*) :=
  (t : L) → (U t → k) →ₗ[k] (V t → k)

/-- Reading the row and column entries identifies graded maps with block coordinates.
The inverse reconstructs each block by linear extension from its columns. -/
noncomputable def blockCoordinates (k : Type*) [Field k] {L : Type*} (U V : L → Type*)
    [∀ t, Fintype (U t)] : BlockHom k U V ≃ₗ[k] (Pair U V → k) where
  toFun F p := F p.1 (Pi.basisFun k (U p.1) p.2.1) p.2.2
  invFun a t := (Pi.basisFun k (U t)).constr k (fun i j => a ⟨t, i, j⟩)
  left_inv F := by
    funext t
    apply (Pi.basisFun k (U t)).ext
    intro i
    rw [Basis.constr_basis]
  right_inv a := by
    funext p
    rcases p with ⟨t, i, j⟩
    simp only [Basis.constr_basis]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Without a diagram presentation, the target Hom-space already has a basis of
elementary maps, indexed by one position in one root block. -/
noncomputable def blockBasis (k : Type*) [Field k] {L : Type*} [Fintype L]
    (U V : L → Type*) [∀ t, Fintype (U t)] [∀ t, Fintype (V t)] :
    Basis (Pair U V) k (BlockHom k U V) :=
  (Pi.basisFun k (Pair U V)).map (blockCoordinates k U V).symm

@[simp] theorem blockCoordinates_blockBasis (k : Type*) [Field k] {L : Type*} [Fintype L]
    (U V : L → Type*) [∀ t, Fintype (U t)] [∀ t, Fintype (V t)] (p : Pair U V) :
    blockCoordinates k U V (blockBasis k U V p) = Pi.basisFun k (Pair U V) p := by
  rw [blockBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]

variable {k ι D : Type*} [Field k] [Fintype ι] [AddCommGroup D] [Module k D]
variable {E : ι → D} {ev : D →ₗ[k] (ι → k)}

/-- The image of each candidate is a single elementary matrix in block coordinates. -/
def MatrixUnitImages (ev : D →ₗ[k] (ι → k)) (E : ι → D) : Prop :=
  ∀ i, ev (E i) = Pi.basisFun k ι i

/-- An elementary matrix has coefficient one at its own position and zero elsewhere. -/
theorem matrixUnitImages_iff [DecidableEq ι] :
    MatrixUnitImages ev E ↔ ∀ i j, ev (E i) j = if j = i then 1 else 0 := by
  constructor
  · intro h i j
    rw [h i, Pi.basisFun_apply]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  · intro h i
    funext j
    rw [h i j, Pi.basisFun_apply]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]

/-- Distinct images separate linear combinations of tree pairs. -/
theorem linearIndependent (h : MatrixUnitImages ev E) : LinearIndependent k E := by
  apply LinearIndependent.of_comp ev
  have heq : ev ∘ E = ⇑(Pi.basisFun k ι) := funext h
  rw [heq]
  exact (Pi.basisFun k ι).linearIndependent

/-- Every target matrix lifts to a linear combination of tree pairs. -/
theorem evaluation_surjective (h : MatrixUnitImages ev E) : Function.Surjective ev := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Pi.basisFun k ι).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨E i, h i⟩

/-- The additional spanning statement in the diagram quotient gives a source basis. -/
noncomputable def basis (h : MatrixUnitImages ev E)
    (hspan : Submodule.span k (Set.range E) = ⊤) : Basis ι k D :=
  Basis.mk (linearIndependent h) hspan.ge

@[simp] theorem basis_apply (h : MatrixUnitImages ev E)
    (hspan : Submodule.span k (Set.range E) = ⊤) (i : ι) :
    basis h hspan i = E i :=
  Basis.mk_apply _ _ _

/-- Under source spanning, evaluation is a linear bijection on this Hom-space. -/
theorem evaluation_bijective (h : MatrixUnitImages ev E)
    (hspan : Submodule.span k (Set.range E) = ⊤) : Function.Bijective ev := by
  let b := basis h hspan
  let e := b.equiv (Pi.basisFun k ι) (Equiv.refl ι)
  have agree : ev = e.toLinearMap := by
    apply b.ext
    intro i
    change ev (b i) = b.equiv _ _ (b i)
    rw [Basis.equiv_apply]
    simpa [b] using h i
  rw [agree]
  exact e.bijective

/-- Formula (5D.4), conditional on the tree-pair evaluation and spanning inputs. -/
theorem finrank_eq_sum {L : Type*} [Fintype L] {U V : L → Type*}
    [∀ t, Fintype (U t)] [∀ t, Fintype (V t)]
    {E : Pair U V → D} {ev : D →ₗ[k] (Pair U V → k)}
    (h : MatrixUnitImages ev E) (hspan : Submodule.span k (Set.range E) = ⊤) :
    Module.finrank k D = ∑ t, Fintype.card (U t) * Fintype.card (V t) := by
  rw [Module.finrank_eq_card_basis (basis h hspan)]
  simp [Pair, Fintype.card_prod]

end TYSemigroups.TreeBasis
