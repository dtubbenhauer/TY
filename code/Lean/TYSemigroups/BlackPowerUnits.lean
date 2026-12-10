import TYSemigroups.BlackPowerBlocks
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Tree pairs of the black graded tensor powers (Lemma 2E.2)

We cut at a single graded line. On a tensor power the equality of its degree
with the tuple product is the left-comb fusion in the skeletal graded category.
The lower tuple is the input and the upper tuple the output. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {S k : Type*} [Field k]

abbrev strand (t : S) : Space S k := (Mat_.embedding (Line S k)).obj ⟨t⟩

def inclusion (M : Space S k) {t : S} (v : Fiber M t) : strand t ⟶ M :=
  fun _ j => ⟨if v.val=j then 1 else 0, fun h => by
    apply if_neg; intro eq; subst j; exact h v.property.symm⟩

def projection (M : Space S k) {t : S} (u : Fiber M t) : M ⟶ strand t :=
  fun i _ => ⟨if i=u.val then 1 else 0, fun h => by
    apply if_neg; intro eq; subst i; exact h u.property⟩

def treePair (M : Space S k) {t : S} (v u : Fiber M t) : End M :=
  projection M u ≫ inclusion M v

theorem treePair_entry (M : Space S k) {t : S} (v u : Fiber M t) (i j : M.ι) :
    (treePair M v u i j).val = if i=u.val ∧ v.val=j then 1 else 0 := by
  simp only [treePair, Mat_.comp_apply, strand, Mat_.embedding_obj_ι,
    Fintype.sum_unique, Line.scalar_comp, projection, inclusion]
  split_ifs <;> simp_all

theorem blocks_treePair (M : Space S k) {t : S} (v u : Fiber M t)
    (s : S) (i j : Fiber M s) :
    blocks M (treePair M v u) s i j = if j.val=u.val ∧ v.val=i.val then 1 else 0 :=
  treePair_entry M v u j.val i.val

/-- When the two middle indices have the same root, their projections and
inclusions pair by the Kronecker delta. -/
theorem inclusion_projection (M : Space S k) {t : S} (z u : Fiber M t) :
    inclusion M z ≫ projection M u = if z=u then 𝟙 _ else 0 := by
  apply Mat_.hom_ext; rintro ⟨⟩ ⟨⟩; apply Subtype.ext
  let ev : ((⟨t⟩ : Line S k) ⟶ ⟨t⟩) →ₗ[k] k :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev ((inclusion M z ≫ projection M u) _ _) = _
  rw [Mat_.comp_apply, map_sum]
  change ∑ x : M.ι, (if z.val=x then (1:k) else 0) * (if x=u.val then 1 else 0) = _
  by_cases h : z=u
  · subst u; simp [eq_comm, Mat_.id_apply]
  · have hn : z.val ≠ u.val := fun e => h (Subtype.ext e)
    simp [h, hn, ite_mul]; rfl

theorem inclusion_projection_other (M : Space S k) {s t : S} (hst : s ≠ t)
    (z : Fiber M s) (u : Fiber M t) :
    inclusion M z ≫ projection M u = 0 := by
  apply Mat_.hom_ext; intro i j; apply Subtype.ext
  exact ((inclusion M z ≫ projection M u) i j).property hst

/-- Formula (2E.2) when the roots match. Multiplication composes the right
factor first. -/
theorem treePair_mul (M : Space S k) {t : S} (v u z w : Fiber M t) :
    treePair M v u * treePair M z w = if u=z then treePair M v w else 0 := by
  change (projection M w ≫ inclusion M z) ≫ (projection M u ≫ inclusion M v) = _
  rw [Category.assoc, ← Category.assoc (inclusion M z), inclusion_projection]
  by_cases h : u=z <;> simp [h, Ne.symm, treePair, eq_comm]

theorem treePair_mul_other (M : Space S k) {s t : S} (hst : s ≠ t)
    (v u : Fiber M t) (z w : Fiber M s) : treePair M v u * treePair M z w = 0 := by
  change (projection M w ≫ inclusion M z) ≫ (projection M u ≫ inclusion M v) = _
  rw [Category.assoc, ← Category.assoc (inclusion M z), inclusion_projection_other M hst]
  simp

/-- The pair of actual maps has precisely one nonzero matrix entry. -/
theorem treePair_single (M : Space S k) {t : S} (v u : Fiber M t) :
    blocks M (treePair M v u) = Pi.single t (Matrix.stdBasisMatrix v u 1) := by
  funext s i j
  by_cases hs : s=t
  · subst s; rw [Pi.single_eq_same, blocks_treePair, Matrix.stdBasisMatrix]
    simp [Subtype.ext_iff, eq_comm, and_comm]
  · rw [Pi.single_eq_of_ne hs, blocks_treePair]
    have h : j.val ≠ u.val := fun h => hs (j.property.symm.trans ((congrArg (fun x => (M.X x).degree) h).trans u.property))
    simp [h]

end
end TYSemigroups.BlackGraded.Powers
