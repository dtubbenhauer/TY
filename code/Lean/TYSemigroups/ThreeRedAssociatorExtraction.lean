import TYSemigroups.TreeResolution
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Matrix.Basic

/-! # The invertible three-red block in an arbitrary category

The rows and columns of the associator and its inverse are extracted from
(4A.4) using only the red-square biproduct and the two binary absorption
isomorphisms. The matrix products are proved by inserting the resolution of
the identity; no invertible array is supplied. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.ThreeRedExtraction
noncomputable section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category C] [Preadditive C] [Linear k C]
  [HasKernels C] {m : C} [Simple m] [FiniteDimensional k (m ⟶ m)]

private def scalar (g : m ⟶ m) : k := Classical.choose (endomorphism_simple_eq_smul_id k g)
private theorem scalar_spec (f : m ⟶ m) : scalar (k := k) f • 𝟙 m = f :=
  Classical.choose_spec (endomorphism_simple_eq_smul_id k f)

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D] {U V W : C}

/-- Row j is the target summand and column i is the source summand. -/
def block (L : Splitting U (fun _ : A => m)) (R : Splitting V (fun _ : B => m))
    (f : U ⟶ V) : Matrix B A k := fun j i => scalar (L.incl i ≫ f ≫ R.proj j)

theorem entry_spec (L : Splitting U (fun _ : A => m)) (R : Splitting V (fun _ : B => m))
    (f : U ⟶ V) (j : B) (i : A) : block (k:=k) L R f j i • 𝟙 m = L.incl i ≫ f ≫ R.proj j :=
  scalar_spec (k := k) _

theorem block_id [DecidableEq A] (L : Splitting U (fun _ : A => m)) : block L L (𝟙 U) = (1 : Matrix A A k) := by
  ext j i
  apply smul_left_injective k (id_nonzero m)
  dsimp only
  rw [entry_spec, Category.id_comp,Matrix.one_apply]
  by_cases h : j = i
  · subst j; simp [L.same]
  · simp [h,L.different (Ne.symm h)]

theorem block_comp (L : Splitting U (fun _ : A => m)) (R : Splitting V (fun _ : B => m))
    (T : Splitting W (fun _ : D => m)) (f : U ⟶ V) (g : V ⟶ W) :
    block L T (f ≫ g) = (block R T g : Matrix D B k) * block L R f := by
  ext j i
  apply smul_left_injective k (id_nonzero m)
  dsimp only
  rw [entry_spec, Matrix.mul_apply, Finset.sum_smul]
  calc
    _ = (L.incl i ≫ f) ≫ (∑ b, R.proj b ≫ R.incl b) ≫ g ≫ T.proj j := by rw [R.complete]; simp
    _ = _ := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro b _
      have h := congrArg₂ (fun x y : m ⟶ m => x ≫ y)
        (entry_spec (k:=k) L R f b i) (entry_spec (k:=k) R T g j b)
      simpa [Category.assoc, smul_smul, mul_comm] using h.symm

/-- The two products of the extracted block and its actual inverse are one. -/
theorem block_inverse [DecidableEq A] (L : Splitting U (fun _ : A => m))
    (R : Splitting V (fun _ : A => m)) (e : U ≅ V) :
    (block L R e.hom : Matrix A A k) * block R L e.inv = 1 ∧
      (block R L e.inv : Matrix A A k) * block L R e.hom = 1 := by
  constructor <;> rw [← block_comp] <;> simp [block_id]

/-- Expanding a morphism in the source fusion trees and target splitting
trees, with the extracted entries of (4A.5). -/
theorem expand (L : Splitting U (fun _ : A => m)) (R : Splitting V (fun _ : B => m)) (f : U ⟶ V) :
    f = ∑ i, ∑ j, (block (k:=k) L R f j i) • (L.proj i ≫ R.incl j) := by
  calc
    f = (∑ i, L.proj i ≫ L.incl i) ≫ f ≫ (∑ j, R.proj j ≫ R.incl j) := by rw [L.complete,R.complete]; simp
    _ = _ := by
      rw [Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun g : m ⟶ m => L.proj i ≫ g ≫ R.incl j) (entry_spec (k:=k) L R f j i)
      simpa [Category.assoc] using h.symm

variable {X Y : A → C}
private def replaceRoots (d : Splitting U X) (e : ∀ a, X a ≅ Y a) : Splitting U Y where
  proj i := d.proj i ≫ (e i).hom
  incl i := (e i).inv ≫ d.incl i
  same i := by simp [Category.assoc, ← Category.assoc (d.incl i), d.same]
  different {i j} h := by simp [Category.assoc, ← Category.assoc (d.incl i), d.different h]
  complete := by simpa [Category.assoc] using d.complete

variable [MonoidalCategory C] [MonoidalPreadditive C]
  (s : Splitting (m ⊗ m) X) (left : ∀ a, X a ⊗ m ≅ m) (right : ∀ a, m ⊗ X a ≅ m)

def leftSplitting : Splitting ((m ⊗ m) ⊗ m) (fun _ : A => m) :=
  replaceRoots (s.map (tensorRight m)) left

def rightSplitting : Splitting (m ⊗ (m ⊗ m)) (fun _ : A => m) :=
  replaceRoots (s.map (tensorLeft m)) right

def associatorMatrix : Matrix A A k :=
  block (leftSplitting s left) (rightSplitting s right) (α_ m m m).hom

def inverseAssociatorMatrix : Matrix A A k :=
  block (rightSplitting s right) (leftSplitting s left) (α_ m m m).inv

/-- In the original category the (b,a) entry is the right projection after
the associator applied to the left inclusion. -/
theorem associatorMatrix_entry (a b : A) :
    (associatorMatrix (k:=k) s left right b a) • 𝟙 m =
      ((left a).inv ≫ (s.incl a ▷ m)) ≫ (α_ m m m).hom ≫ (m ◁ s.proj b) ≫ (right b).hom :=
  entry_spec (leftSplitting s left) (rightSplitting s right) _ b a

theorem associatorMatrix_inverse [DecidableEq A] :
    associatorMatrix (k:=k) s left right * inverseAssociatorMatrix s left right = 1 ∧
      inverseAssociatorMatrix (k:=k) s left right * associatorMatrix s left right = 1 :=
  block_inverse _ _ _

theorem associatorMatrix_isUnit [DecidableEq A] : IsUnit (associatorMatrix (k:=k) s left right) :=
  ⟨⟨_,_,(associatorMatrix_inverse (k:=k) s left right).1,(associatorMatrix_inverse (k:=k) s left right).2⟩,rfl⟩

end
end TYSemigroups.ThreeRedExtraction
