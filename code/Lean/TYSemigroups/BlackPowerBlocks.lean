import TYSemigroups.BlackPowerCounting
import TYSemigroups.AdditiveEvaluation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Endomorphism blocks for the black tensor powers (§2E)

A morphism is a matrix on the actual summands of a finite graded object.
Restriction to matching degrees gives all the matrix blocks; extension by zero
is its inverse. Rows are targets and columns are sources. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {S k : Type*} [Field k]
abbrev Fiber (M : Space S k) (s : S) := {i : M.ι // (M.X i).degree = s}
abbrev Matrices (M : Space S k) := (s : S) → Matrix (Fiber M s) (Fiber M s) k
private def scalarMap (X Y : Line S k) : (X ⟶ Y) →ₗ[k] k where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The output index is the row in a block, the input index its column. -/
def coordinates (M : Space S k) (f : End M) : Matrices M := fun _ i j => (f j.val i.val).val

def extend (M : Space S k) (B : Matrices M) : End M := fun i j =>
  if h : (M.X i).degree = (M.X j).degree then
    ⟨B (M.X i).degree ⟨j,h.symm⟩ ⟨i,rfl⟩, fun hn => (hn h).elim⟩ else 0

theorem coordinates_extend (M : Space S k) (B : Matrices M) : coordinates M (extend M B) = B := by
  funext t i j
  rcases i with ⟨i,hi⟩
  rcases j with ⟨j,hj⟩
  cases hj
  simp only [coordinates, extend, dif_pos hi.symm]

theorem extend_coordinates (M : Space S k) (f : End M) : extend M (coordinates M f) = f := by
  apply Mat_.hom_ext; intro i j; apply Subtype.ext
  by_cases h : (M.X i).degree = (M.X j).degree
  · simp only [extend, coordinates, dif_pos h]
  · simp only [extend, dif_neg h, (f i j).property h]; rfl

def linearCoordinates (M : Space S k) : End M ≃ₗ[k] Matrices M where
  toFun := coordinates M
  invFun := extend M
  left_inv := extend_coordinates M
  right_inv := coordinates_extend M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_mul (M : Space S k) (f g : End M) :
    coordinates M (f*g) = coordinates M f * coordinates M g := by
  funext t i j
  change (scalarMap (M.X j.val) (M.X i.val)) ((g ≫ f) j.val i.val) =
    (coordinates M f t * coordinates M g t) i j
  rw [Mat_.comp_apply, map_sum, Matrix.mul_apply]
  let W := fun x : M.ι => (g j.val x).val * (f x i.val).val
  change ∑ x, W x = _
  have z := Fintype.sum_subtype_add_sum_subtype (fun x : M.ι => (M.X x).degree=t) W
  have hz : (∑ x : {v : M.ι // (M.X v).degree ≠ t}, W x.val) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have ne : (M.X j.val).degree ≠ (M.X x.val).degree := by rw [j.property]; exact Ne.symm x.property
    simp [W, (g j.val x.val).property ne]
  rw [hz, add_zero] at z
  rw [← z]
  apply Finset.sum_congr rfl; intro x _; exact mul_comm ..

/-- All endomorphisms of a finite sum of black lines, multiplied by stacking. -/
def blocks (M : Space S k) : End M ≃ₐ[k] Matrices M :=
  AlgEquiv.ofLinearEquiv (linearCoordinates M) (by
    funext t i j
    change ((𝟙 M) j.val i.val).val = (1 : Matrix _ _ k) i j
    by_cases h : i=j
    · subst j; simp
    · rw [Mat_.id_apply_of_ne _ _ _ (fun e => h (Subtype.ext e.symm)), Matrix.one_apply_ne h]
      rfl) (coordinates_mul M)

theorem blocks_entry (M : Space S k) (f : End M) (t : S) (v u : Fiber M t) :
    blocks M f t v u = (f u.val v.val).val := rfl

variable [Semigroup S] [Fintype S] (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

/-- (2E.4) for the actual endomorphism algebra of the positive tensor power.
An empty tuple fiber has the zero matrix block. -/
def powerBlocks (n : ℕ) : End (power ω hω n) ≃ₐ[k] ((t : S) → Matrix (Tuples S n t) (Tuples S n t) k) :=
  (blocks (power ω hω n)).trans
    (AlgEquiv.piCongrRight fun t => Matrix.reindexAlgEquiv k k (degreeTupleEquiv ω hω n t))

theorem power_finrank (n : ℕ) :
    Module.finrank k (End (power ω hω n)) = ∑ t : S, (count n t)^2 := by
  rw [(powerBlocks ω hω n).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, count, pow_two]

end
end TYSemigroups.BlackGraded.Powers
