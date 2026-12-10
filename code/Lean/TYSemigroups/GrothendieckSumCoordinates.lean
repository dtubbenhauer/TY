import TYSemigroups.BlackSemisimpleRecognition
import TYSemigroups.FusionSemisimplicityClosure

/-! # Simple coordinates on a possibly nonsemisimple category's semisimple part

Only the labelled simple endomorphism spaces must be finite dimensional.
The ambient realization of matrices is fully faithful, and its essential image
consists precisely of the finite sums of those simples. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity
noncomputable section
variable {L k C : Type*} [Field k] [IsAlgClosed k] [Category C] [Abelian C]
    [Linear k C] [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    (X : L → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]

omit [HasFiniteBiproducts C] in
private theorem ambientBiadditive : (Semigroupal.ofMonoidal C).Biadditive where
  zero_left f := by simp [Semigroupal.ofMonoidal]
  zero_right f := by simp [Semigroupal.ofMonoidal]
  add_left f g h := by simp [Semigroupal.ofMonoidal, MonoidalPreadditive.add_tensor]
  add_right f g h := by simp [Semigroupal.ofMonoidal, MonoidalPreadditive.tensor_add]

private abbrev matrices := BlackAssociator.realization (k := k) (Semigroupal.ofMonoidal C) X ambientBiadditive
private def realizesSum (U : BlackGraded.Space L k) :
    (matrices X).obj U ≅ ⨁ fun i => X (U.X i).degree := by
  let E := (Semigroupal.embeddingEquivalence (Semigroupal.ofMonoidal C) ambientBiadditive).underlying
  let Z := (Semigroupal.entryFunctor (BlackAssociator.lineFunctor (k:=k) X)).obj U
  exact E.inverse.mapIso (Semigroupal.singletonBiproduct Z) ≪≫ (E.unitIso.app (⨁ Z.X)).symm

local notation "P" => (SumOf X : ObjectProperty C)

private def imageFunctor : BlackGraded.Space L k ⥤ (ObjectProperty.FullSubcategory P) :=
  ObjectProperty.lift P (matrices X) fun U => ⟨U.ι, inferInstance, fun i => (U.X i).degree, ⟨realizesSum X U⟩⟩

variable (labels : ∀ {a b}, (X a ≅ X b) → a = b)

include labels in
private theorem equivImage : (imageFunctor (k:=k) X).IsEquivalence := by
  letI : (BlackAssociator.lineFunctor (k:=k) X).Full := BlackAssociator.lineFunctor_full X labels
  let E := (Semigroupal.embeddingEquivalence (Semigroupal.ofMonoidal C) ambientBiadditive).underlying
  let F := Semigroupal.entryFunctor (BlackAssociator.lineFunctor (k:=k) X) ⋙ E.inverse
  letI : (matrices (k:=k) X).Full := inferInstanceAs F.Full
  letI : (matrices (k:=k) X).Faithful := inferInstanceAs F.Faithful
  letI : (imageFunctor (k:=k) X).Full := inferInstanceAs (ObjectProperty.lift P (matrices X) _).Full
  letI : (imageFunctor (k:=k) X).Faithful := inferInstanceAs (ObjectProperty.lift P (matrices X) _).Faithful
  letI : (imageFunctor (k:=k) X).EssSurj := by
    constructor
    intro Y
    obtain ⟨J,hJ,t,⟨e⟩⟩ := Y.property
    let Z : BlackGraded.Space L k := ⟨J, fun j => ⟨t j⟩⟩
    exact ⟨Z, ⟨ObjectProperty.isoMk P (realizesSum X Z ≪≫ e.symm)⟩⟩
  exact {}

/-- The grading by the simple labels on the actual full subcategory. -/
def sumCoordinates : BlackGraded.Space L k ≌ (ObjectProperty.FullSubcategory P) := by
  letI := equivImage (k:=k) X labels
  exact (imageFunctor X).asEquivalence

instance : (sumCoordinates (k:=k) X labels).functor.Additive where
  map_add {_ _} f g := (matrices (k:=k) X).map_add (f:=f) (g:=g)

instance : (sumCoordinates (k:=k) X labels).functor.Linear k where
  map_smul {_ _} f a := (matrices (k:=k) X).map_smul a f

abbrev simpleObject (a : L) : (ObjectProperty.FullSubcategory P) := ⟨X a, SumOf.single a⟩
private abbrev line (a : L) := (Mat_.embedding (BlackGraded.Line L k)).obj ⟨a⟩

def sumCoordinates_line (a : L) :
    (sumCoordinates X labels).functor.obj (line (k:=k) a) ≅ simpleObject X a :=
  ObjectProperty.isoMk P (realizesSum X (line (k:=k) a) ≪≫ biproductUniqueIso (fun _ : PUnit => X a))

end
end TYSemigroups.FusionSemisimplicity
