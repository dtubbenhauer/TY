import TYSemigroups.DiagramTensor
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Products.Basic

/-! Tensor of finite formal sums of presented diagrams. On each source/target
pair of summands the entry is the juxtaposition of the two diagram entries. -/

open CategoryTheory
namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

abbrev DiagramSum := Mat_ (Object R)

def sumTensorObj (M N : DiagramSum R) : DiagramSum R where
  ι := M.ι × N.ι
  X ij := ⟨(M.X ij.1).word.append (N.X ij.2).word⟩

noncomputable def sumTensorMap {M N M' N' : DiagramSum R} (f : M ⟶ M') (g : N ⟶ N') :
    sumTensorObj R M N ⟶ sumTensorObj R M' N' :=
  fun i j => tensorQ R (f i.1 j.1) (g i.2 j.2)

theorem sumTensorMap_comp {L M N L' M' N' : DiagramSum R}
    (f : L ⟶ M) (g : M ⟶ N) (h : L' ⟶ M') (i : M' ⟶ N') :
    sumTensorMap R (f ≫ g) (h ≫ i) = sumTensorMap R f h ≫ sumTensorMap R g i := by
  apply Mat_.hom_ext
  intro x y
  change tensorQ R (∑ a, compQ R (f x.1 a) (g a y.1)) (∑ b, compQ R (h x.2 b) (i b y.2)) =
    ∑ ab : M.ι × M'.ι, compQ R (tensorQ R (f x.1 ab.1) (h x.2 ab.2))
      (tensorQ R (g ab.1 y.1) (i ab.2 y.2))
  rw [Fintype.sum_prod_type]
  simp only [map_sum, LinearMap.sum_apply, tensorQ_interchange]
  exact Finset.sum_comm

theorem sumTensorMap_id (M N : DiagramSum R) :
    sumTensorMap R (𝟙 M) (𝟙 N) = 𝟙 (sumTensorObj R M N) := by
  classical
  apply Mat_.hom_ext
  rintro ⟨i,j⟩ ⟨a,b⟩
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      rw [Mat_.id_apply_self]
      change tensorQ R ((𝟙 M : Mat_.Hom M M) i i) ((𝟙 N : Mat_.Hom N N) j j) = _
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      change tensorQ R (ofRaw R (Raw.id _)) (ofRaw R (Raw.id _)) = ofRaw R (Raw.id _)
      rw [tensorQ_ofRaw]
      exact law_eq R (.tensor_id _ _)
    · rw [Mat_.id_apply_of_ne _ _ _ (fun H => hj (congrArg Prod.snd H))]
      change tensorQ R ((𝟙 M : Mat_.Hom M M) i i) ((𝟙 N : Mat_.Hom N N) j b) = 0
      rw [Mat_.id_apply_of_ne _ _ _ hj, map_zero]
  · rw [Mat_.id_apply_of_ne _ _ _ (fun H => hi (congrArg Prod.fst H))]
    change tensorQ R ((𝟙 M : Mat_.Hom M M) i a) ((𝟙 N : Mat_.Hom N N) j b) = 0
    rw [Mat_.id_apply_of_ne _ _ _ hi, map_zero, LinearMap.zero_apply]

/-- Bilinear extension of the diagram tensor to finite direct sums. -/
noncomputable def sumTensorFunctor : (DiagramSum R × DiagramSum R) ⥤ DiagramSum R where
  obj X := sumTensorObj R X.1 X.2
  map f := sumTensorMap R f.1 f.2
  map_id X := sumTensorMap_id R X.1 X.2
  map_comp f g := sumTensorMap_comp R f.1 g.1 f.2 g.2

end TYSemigroups.Diagram
