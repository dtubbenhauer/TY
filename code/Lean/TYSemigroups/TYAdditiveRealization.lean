import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TYSemigroups.CategoricalTYExistence
import TYSemigroups.BlackSemisimpleRecognition

/-! # Comparing the additive categories underlying two TY realizations
Both sides use the same simple-coordinate category. The resulting equivalence
preserves every specified strand. Its unit and binary comparison isomorphisms
are built from the given fusion vertices and finite biproducts. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)

omit [IsAlgClosed k] in
private theorem biadd : (Semigroupal.ofMonoidal M.C).Biadditive where
  zero_left f := by simp [Semigroupal.ofMonoidal]
  zero_right f := by simp [Semigroupal.ofMonoidal]
  add_left f g h := by simp [Semigroupal.ofMonoidal,MonoidalPreadditive.add_tensor]
  add_right f g h := by simp [Semigroupal.ofMonoidal,MonoidalPreadditive.tensor_add]

private abbrev realize := BlackAssociator.realization (k:=k) (Semigroupal.ofMonoidal M.C) M.strand (biadd M)

def additiveCoordinates : BlackGraded.Space (Option A) k ≌ M.C := by
  letI := BlackAssociator.realization_isEquivalence (k:=k) (Semigroupal.ofMonoidal M.C) M.strand
    (biadd M) M.labels (fun Y => by obtain ⟨n,f,⟨e⟩⟩ := M.decomposes Y; exact ⟨n,f,⟨e.symm⟩⟩)
  exact (realize M).asEquivalence

private abbrev strandLine (a : Option A) := (Mat_.embedding (BlackGraded.Line (Option A) k)).obj ⟨a⟩

def coordinates_strand (a : Option A) : (additiveCoordinates M).functor.obj (strandLine (k:=k) a) ≅ M.strand a := by
  let E := (Semigroupal.embeddingEquivalence (Semigroupal.ofMonoidal M.C) (biadd M)).underlying
  let Z := (Semigroupal.entryFunctor (BlackAssociator.lineFunctor (k:=k) M.strand)).obj (strandLine (k:=k) a)
  change E.inverse.obj Z ≅ M.strand a
  refine E.inverse.mapIso (Semigroupal.singletonBiproduct Z) ≪≫ (E.unitIso.app (⨁ Z.X)).symm ≪≫ ?_
  exact biproductUniqueIso (fun _ : PUnit => M.strand a)

instance : (additiveCoordinates M).functor.Additive := inferInstanceAs (realize M).Additive
instance : (additiveCoordinates M).functor.Linear k := inferInstanceAs ((realize M).Linear k)

/-- An actual equivalence of the underlying linear categories, defined for
arbitrary realizations with this label set. -/
def additiveEquivalence : M.C ≌ N.C := (additiveCoordinates M).symm.trans (additiveCoordinates N)

instance : (additiveEquivalence M N).functor.Additive :=
  inferInstanceAs ((additiveCoordinates M).inverse ⋙ (additiveCoordinates N).functor).Additive
instance : (additiveEquivalence M N).functor.Linear k :=
  inferInstanceAs (((additiveCoordinates M).inverse ⋙ (additiveCoordinates N).functor).Linear k)

private abbrev commonFunctor := (additiveEquivalence M N).functor
local notation "F" => commonFunctor M N
def preservesStrand (a : Option A) : (F).obj (M.strand a) ≅ N.strand a :=
  (additiveCoordinates N).functor.mapIso
    ((additiveCoordinates M).inverse.mapIso (coordinates_strand M a).symm ≪≫
      ((additiveCoordinates M).unitIso.app _).symm) ≪≫ coordinates_strand N a

/-- The unit isomorphism with the orientation of a monoidal functor. -/
def unitComparison : 𝟙_ N.C ≅ (F).obj (𝟙_ M.C) :=
  N.unit.symm ≪≫ (preservesStrand M N (some 1)).symm ≪≫ (F).mapIso M.unit

/-- Objectwise tensor comparison on the simple pairs. Its red-red component
uses the biproduct map on every black channel. -/
def binaryComparison (a b : Option A) :
    (F).obj (M.strand a) ⊗ (F).obj (M.strand b) ≅ (F).obj (M.strand a ⊗ M.strand b) := by
  refine (preservesStrand M N a ⊗ preservesStrand M N b) ≪≫ ?_
  cases a with
  | some x =>
    cases b with
    | some y => exact N.blackBlack x y ≪≫ (preservesStrand M N _).symm ≪≫ (F).mapIso (M.blackBlack x y).symm
    | none => exact N.blackRed x ≪≫ (preservesStrand M N _).symm ≪≫ (F).mapIso (M.blackRed x).symm
  | none =>
    cases b with
    | some y => exact N.redBlack y ≪≫ (preservesStrand M N _).symm ≪≫ (F).mapIso (M.redBlack y).symm
    | none =>
      exact N.redSquare ≪≫ biproduct.mapIso (fun x : A => (preservesStrand M N (some x)).symm) ≪≫
        biproduct.isoProduct _ ≪≫ (PreservesProduct.iso (F) (fun x : A => M.strand (some x))).symm ≪≫
        (F).mapIso (biproduct.isoProduct _).symm ≪≫ (F).mapIso M.redSquare.symm
end
end TYSemigroups.TYChannels.Realization
