import TYSemigroups.ErasedEvaluation
import TYSemigroups.AdditiveDiagramTensor

/-! Juxtaposition on matrices of reduced words. Concatenate the two actual
reduced lists at each pair of summands. Passing to nonempty representatives
intertwines this operation with the positive diagram tensor by contracting
global units individually at each summand. -/

open CategoryTheory

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [Group A] [Monoid S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- Finite sums of reduced words tensor by concatenating their lists. -/
def sumTensorObj (M N : Mat_ (Object R)) : Mat_ (Object R) where
  ι := M.ι × N.ι
  X ij := ⟨(M.X ij.1).word ++ (N.X ij.2).word⟩

/-- Juxtapose each pair of matrix entries with the erasing tensor on words. -/
noncomputable def sumTensorMap {M N M' N' : Mat_ (Object R)} (f : M ⟶ M') (g : N ⟶ N') :
    sumTensorObj R M N ⟶ sumTensorObj R M' N' :=
  fun i j => tensorHom R (U := (M.X i.1).word) (V := (M'.X j.1).word)
    (X := (N.X i.2).word) (Y := (N'.X j.2).word) (f i.1 j.1) (g i.2 j.2)

section Global

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

local notation "D" => globalRelations I χ τ
local notation "Φ" => sumToPositive (I := I) (χ := χ) (τ := τ)

/-- The comparison is the genuine fusion/splitting isomorphism of each
pair of summands, with the same pair of external copy indices. -/
noncomputable def sumAppendContract (M N : Mat_ (Object D)) :
    Diagram.sumTensorObj D ((Φ).obj M) ((Φ).obj N) ≅ (Φ).obj (sumTensorObj D M N) :=
  permuteIso (Equiv.refl (M.ι × N.ι))
    (fun i => appendContract D (M.X i.1).word (N.X i.2).word)

/-- Passing to positive representatives commutes with tensor on all matrices
of reduced diagram morphisms. -/
theorem sumAppendContract_natural {M N M' N' : Mat_ (Object D)} (f : M ⟶ M') (g : N ⟶ N') :
    (sumAppendContract I χ τ M N).hom ≫ (Φ).map (sumTensorMap D f g) =
      Diagram.sumTensorMap D ((Φ).map f) ((Φ).map g) ≫ (sumAppendContract I χ τ M' N').hom := by
  apply Mat_.hom_ext
  intro i j
  let src := Equiv.refl (M.ι × N.ι)
  let dst := Equiv.refl (M'.ι × N'.ι)
  change (permuteMap (M := Diagram.sumTensorObj D ((Φ).obj M) ((Φ).obj N)) (N := (Φ).obj (sumTensorObj D M N)) src _ ≫ (Φ).map (sumTensorMap D f g)) i j =
    (Diagram.sumTensorMap D ((Φ).map f) ((Φ).map g) ≫ permuteMap (M := Diagram.sumTensorObj D ((Φ).obj M') ((Φ).obj N')) (N := (Φ).obj (sumTensorObj D M' N')) dst _) i (dst j)
  rw [permuteMap_post]
  refine Eq.trans ?_ (permuteMap_pre (N := Diagram.sumTensorObj D ((Φ).obj M') ((Φ).obj N'))
    (P := (Φ).obj (sumTensorObj D M' N')) dst
    (fun a => (appendContract D (M'.X a.1).word (N'.X a.2).word).hom)
    (Diagram.sumTensorMap D ((Φ).map f) ((Φ).map g)) i j).symm
  change (appendContract D (M.X i.1).word (N.X i.2).word).hom ≫
      ((appendContract D (M.X i.1).word (N.X i.2).word).inv ≫ _ ≫ _) = _
  simp
  rfl

theorem sumTensorMap_id (M N : Mat_ (Object D)) : sumTensorMap D (𝟙 M) (𝟙 N) = 𝟙 (sumTensorObj D M N) := by
  apply (Φ).map_injective
  apply (cancel_epi (sumAppendContract I χ τ M N).hom).1
  rw [sumAppendContract_natural]
  simp [Diagram.sumTensorMap_id]

theorem sumTensorMap_comp {L M N L' M' N' : Mat_ (Object D)}
    (f : L ⟶ M) (g : M ⟶ N) (h : L' ⟶ M') (i : M' ⟶ N') :
    sumTensorMap D (f ≫ g) (h ≫ i) = sumTensorMap D f h ≫ sumTensorMap D g i := by
  apply (Φ).map_injective
  apply (cancel_epi (sumAppendContract I χ τ L L').hom).1
  rw [Functor.map_comp, sumAppendContract_natural, ← Category.assoc, sumAppendContract_natural,
    Category.assoc, sumAppendContract_natural, ← Category.assoc, ← Diagram.sumTensorMap_comp]
  simp

/-- The genuine bifunctor on matrix diagrams with possibly empty boundaries. -/
noncomputable def sumTensorFunctor : (Mat_ (Object D) × Mat_ (Object D)) ⥤ Mat_ (Object D) where
  obj X := sumTensorObj D X.1 X.2
  map f := sumTensorMap D f.1 f.2
  map_id X := sumTensorMap_id I χ τ X.1 X.2
  map_comp f g := sumTensorMap_comp I χ τ f.1 g.1 f.2 g.2

end Global
end TYSemigroups.Diagram.ErasedWord
