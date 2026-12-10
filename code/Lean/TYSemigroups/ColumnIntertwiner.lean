import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.Matrix.Mul

/-! Simple modules of an endomorphism ring from a resolution by simple summands. -/
namespace TYSemigroups.Diagram.RedCells
open CategoryTheory
variable {C : Type*} [Category C] [Preadditive C] {X T : C}

/-- Compose a row and a column, retaining the endomorphism ring as codomain. -/
def rowColumn (p : X ⟶ T) (v : T ⟶ X) : End X := p ≫ v

/-- Evaluating a column on a vector of any left module. The chosen row
turns the column into a genuine endomorphism of the whole object. -/
def columnMap {M : Type*} [AddCommGroup M] [Module (End X) M] (p : X ⟶ T) (v : M) :
    (T ⟶ X) →ₗ[End X] M where
  toFun w := rowColumn p w • v
  map_add' w z := by
    have h : rowColumn p (w + z) = rowColumn p w + rowColumn p z := Preadditive.comp_add ..
    rw [h, add_smul]
  map_smul' f w := by
    change rowColumn p (w ≫ f) • v = f • rowColumn p w • v
    rw [← mul_smul]
    change _ = rowColumn (p ≫ w) f • v
    exact congrArg (fun z : End X => z • v) (Category.assoc p w f).symm


/-- Resolve a nonzero vector by the diagonal tree pairs. A surviving summand
gives a nonzero intertwiner from its column space into the arbitrary simple module. -/
theorem exists_simple_column {ι : Type*} [Fintype ι] (T : ι → C) (Λ : ι → Type*)
    [∀ t, Fintype (Λ t)] (P : ∀ t, Λ t → (X ⟶ T t)) (J : ∀ t, Λ t → (T t ⟶ X))
    (h1 : ∑ t, ∑ a, rowColumn (P t a) (J t a) = 1)
    (hs : ∀ t, Nonempty (Λ t) → IsSimpleModule (End X) (T t ⟶ X))
    (M : Type*) [AddCommGroup M] [Module (End X) M] [IsSimpleModule (End X) M] :
    ∃ t, Nonempty (Λ t) ∧ Nonempty ((T t ⟶ X) ≃ₗ[End X] M) := by
  classical
  letI := IsSimpleModule.nontrivial (End X) M
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  obtain ⟨t,a,ha⟩ : ∃ t a, rowColumn (P t a) (J t a) • v ≠ 0 := by
    by_contra! h
    apply hv
    calc
      v = (1 : End X) • v := (one_smul _ _).symm
      _ = 0 := by rw [← h1]; simp only [Finset.sum_smul, h, Finset.sum_const_zero]
  let F := columnMap (P t a) v
  have hn : F ≠ 0 := fun hz => ha (congrArg (fun f : (T t ⟶ X) →ₗ[End X] M => f (J t a)) hz)
  letI := hs t ⟨a⟩
  exact ⟨t, ⟨a⟩, ⟨LinearEquiv.ofBijective F (LinearMap.bijective_of_ne_zero hn)⟩⟩

/-- A matrix with one nonzero column can carry any given nonzero column vector to
any target vector, over an arbitrary field. -/
theorem exists_mulVec_eq {k ι : Type*} [Field k] [Fintype ι]
    (v w : ι → k) (hv : v ≠ 0) : ∃ m : Matrix ι ι k, m.mulVec v = w := by
  classical
  obtain ⟨j,hj⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨Matrix.of (fun i j' => if j' = j then w i / v j else 0), ?_⟩
  funext i
  simp [Matrix.mulVec, dotProduct, ite_mul, hj]

end TYSemigroups.Diagram.RedCells
