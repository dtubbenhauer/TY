import TYSemigroups.BlackGradedSums
import TYSemigroups.BlackCocycleNormalization
import Mathlib.CategoryTheory.Monoidal.Category

/-! Unit of the twisted graded category. On finite sums the unit has one copy
of the line of degree one. Both unitors simply remove that tensor factor.
The normalized cocycle supplies the middle-unit value used in the triangle. -/
open CategoryTheory
namespace TYSemigroups.Semigroupal

variable {C : Type*} [Category C] (P : Semigroupal C)

/-- Coherent unit data for a semigroupal category. -/
structure UnitData where
  obj : C
  left : ∀ X, P.tensor obj X ≅ X
  right : ∀ X, P.tensor X obj ≅ X
  left_natural : ∀ {X Y} (f : X ⟶ Y), P.tensorMap (𝟙 obj) f ≫ (left Y).hom = (left X).hom ≫ f
  right_natural : ∀ {X Y} (f : X ⟶ Y), P.tensorMap f (𝟙 obj) ≫ (right Y).hom = (right X).hom ≫ f
  triangle : ∀ X Y, (P.assocIso X obj Y).hom ≫ P.tensorMap (𝟙 X) (left Y).hom =
    P.tensorMap (right X).hom (𝟙 Y)

variable {P} (U : P.UnitData)

/-- Add the unit to the specified tensor without transporting its constraints. -/
def UnitData.monoidal : MonoidalCategory C := by
  letI : MonoidalCategoryStruct C :=
    { tensorObj := P.tensor, whiskerLeft := fun X _ _ f => P.tensorMap (𝟙 X) f,
      whiskerRight := fun f Y => P.tensorMap f (𝟙 Y), tensorHom := P.tensorMap,
      tensorUnit := U.obj, associator := P.assocIso, leftUnitor := U.left, rightUnitor := U.right }
  exact MonoidalCategory.ofTensorHom P.tensor_id (by intros; rfl) (by intros; rfl)
    (fun f g h j => P.tensor_comp f g h j) (fun f g h => P.assoc_natural f g h)
    (fun f => U.left_natural f) (fun f => U.right_natural f) P.pentagon U.triangle

variable [Preadditive C] (hP : P.Biadditive)
open MatTensor Diagram

abbrev UnitData.sumUnit := (Mat_.embedding C).obj U.obj

noncomputable def UnitData.sumLeft (M : Mat_ C) : MatTensor.obj P U.sumUnit M ≅ M :=
  permuteIso (Equiv.punitProd M.ι) (fun i => U.left (M.X i.2))

noncomputable def UnitData.sumRight (M : Mat_ C) : MatTensor.obj P M U.sumUnit ≅ M :=
  permuteIso (Equiv.prodPUnit M.ι) (fun i => U.right (M.X i.1))

private theorem sumLeft_hom (M : Mat_ C) : (U.sumLeft M).hom =
    permuteMap (M := MatTensor.obj P U.sumUnit M) (N := M) (Equiv.punitProd M.ι) (fun i => (U.left (M.X i.2)).hom) := rfl
private theorem sumRight_hom (M : Mat_ C) : (U.sumRight M).hom =
    permuteMap (M := MatTensor.obj P M U.sumUnit) (N := M) (Equiv.prodPUnit M.ι) (fun i => (U.right (M.X i.1)).hom) := rfl

/-- The tensor unit and the triangle on every matrix object, including the empty sum. -/
noncomputable def UnitData.onSums : (P.onSums hP).UnitData where
  obj := U.sumUnit
  left := U.sumLeft
  right := U.sumRight
  left_natural {X Y} f := by
    change MatTensor.map P (𝟙 U.sumUnit) f ≫ (U.sumLeft Y).hom = (U.sumLeft X).hom ≫ f
    rw [sumLeft_hom, sumLeft_hom]
    symm
    apply permute_naturality
    intro i j
    change (U.left _).hom ≫ _ = P.tensorMap ((𝟙 U.sumUnit) i.1 j.1) _ ≫ _
    have h : i.1 = j.1 := @Subsingleton.elim PUnit inferInstance _ _
    rw [Mat_.id_apply, dif_pos h]
    exact (U.left_natural (f i.2 j.2)).symm
  right_natural {X Y} f := by
    change MatTensor.map P f (𝟙 U.sumUnit) ≫ (U.sumRight Y).hom = (U.sumRight X).hom ≫ f
    rw [sumRight_hom, sumRight_hom]
    symm
    apply permute_naturality
    intro i j
    change (U.right _).hom ≫ _ = P.tensorMap _ ((𝟙 U.sumUnit) i.2 j.2) ≫ _
    have h : i.2 = j.2 := @Subsingleton.elim PUnit inferInstance _ _
    rw [Mat_.id_apply, dif_pos h]
    exact (U.right_natural (f i.1 j.1)).symm
  triangle X Y := by
    change (associator P X U.sumUnit Y).hom ≫ MatTensor.map P (𝟙 X) (U.sumLeft Y).hom =
      MatTensor.map P (U.sumRight X).hom (𝟙 Y)
    simp only [associator_hom, sumLeft_hom, sumRight_hom, ← permute_id X, ← permute_id Y,
      map_permute P hP, permute_comp]
    apply permute_ext
    intro i
    exact U.triangle (X.X i.1.1) (Y.X i.2)

end TYSemigroups.Semigroupal
namespace TYSemigroups.BlackGraded
variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

/-- The global-unit line and its unitors in the normalized black theory. -/
def Line.unitData (hn : BlackCocycle.Normalized ω) : (Line.semigroupal ω hω).UnitData where
  obj := ⟨1⟩
  left X := unitIso (one_mul X.degree) 1
  right X := unitIso (mul_one X.degree) 1
  left_natural f := by apply Subtype.ext; change (1 * f.val) * 1 = 1 * f.val; simp
  right_natural f := by apply Subtype.ext; change (f.val * 1) * 1 = 1 * f.val; simp
  triangle X Y := by
    apply Subtype.ext
    change (ω X.degree 1 Y.degree : k) * (1 * 1) = 1 * 1
    rw [hn.2.1]
    simp

/-- Monoidal category of finite sums of homogeneous lines; the empty word
evaluates in the global degree one. -/
noncomputable def monoidal (hn : BlackCocycle.Normalized ω) : MonoidalCategory (Space S k) :=
  ((Line.unitData ω hω hn).onSums (Line.tensor_biadditive ω hω)).monoidal

end TYSemigroups.BlackGraded
