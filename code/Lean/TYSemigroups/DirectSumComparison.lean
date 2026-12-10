import TYSemigroups.TensorBiproduct
import TYSemigroups.AdditiveDiagramTensor
import TYSemigroups.TensorNaturality

/-! # The fixed-comb tensor comparison on formal finite sums -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
namespace TYSemigroups.Diagram

universe u v w
variable {A : Type v} {S : Type u} {k : Type w} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S)

variable (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
local notation "B" => fixedBlockFunctor I χ τ hτ
local notation "E" => additiveEvaluation I χ τ hτ
local notation "T" => familyTensorMap I

/-- The evaluated component family of a formal sum. -/
noncomputable abbrev sumTerms (M : DiagramSum D) : M.ι → ChannelFamily.{u} (Option S) k :=
  fun i => (B).obj (M.X i)

/-- The strong tensor comparison on two finite direct sums. -/
noncomputable def sumTensorComparison (M N : DiagramSum D) :
    familyTensor I ((E).obj M) ((E).obj N) ≅ (E).obj (sumTensorObj D M N) :=
  distributeIsoMap I (sumTerms I χ hτ M) (sumTerms I χ hτ N) (sumTerms I χ hτ (sumTensorObj D M N)) (fun ij : M.ι × N.ι => fixedTensorIso I χ hτ (M.X ij.1) (N.X ij.2))

@[reassoc (attr := simp)]
theorem sumTensorComparison_ι (M N : DiagramSum D) (i : M.ι) (j : N.ι) :
    T (biproduct.ι (sumTerms I χ hτ M) i) (biproduct.ι (sumTerms I χ hτ N) j) ≫
      (sumTensorComparison I χ hτ M N).hom =
      (fixedTensorIso I χ hτ (M.X i) (N.X j)).hom ≫
        biproduct.ι (sumTerms I χ hτ (sumTensorObj D M N)) (i,j) :=
  distributeIsoMap_ι I (sumTerms I χ hτ M) (sumTerms I χ hτ N) (sumTerms I χ hτ (sumTensorObj D M N))
    (fun q : M.ι × N.ι => fixedTensorIso I χ hτ (M.X q.1) (N.X q.2)) (i,j)

@[reassoc (attr := simp)]
theorem sumTensorComparison_π (M N : DiagramSum D) (i : M.ι) (j : N.ι) :
    (sumTensorComparison I χ hτ M N).hom ≫
        biproduct.π (sumTerms I χ hτ (sumTensorObj D M N)) (i,j) =
      T (biproduct.π (sumTerms I χ hτ M) i) (biproduct.π (sumTerms I χ hτ N) j) ≫
        (fixedTensorIso I χ hτ (M.X i) (N.X j)).hom :=
  distributeIsoMap_π I (sumTerms I χ hτ M) (sumTerms I χ hτ N) (sumTerms I χ hτ (sumTensorObj D M N))
    (fun q : M.ι × N.ι => fixedTensorIso I χ hτ (M.X q.1) (N.X q.2)) (i,j)

/-- Naturality on arbitrary matrices of finite sums of presented diagrams. -/
theorem sumTensorComparison_natural {M N M' N' : DiagramSum D}
    (f : M ⟶ M') (g : N ⟶ N') :
    (sumTensorComparison I χ hτ M N).hom ≫ (E).map (sumTensorMap D f g) =
      T ((E).map f) ((E).map g) ≫ (sumTensorComparison I χ hτ M' N').hom := by
  apply tensorBiproduct_ext I (sumTerms I χ hτ M) (sumTerms I χ hτ N)
  intro i j
  apply biproduct.hom_ext (f := sumTerms I χ hτ (sumTensorObj D M' N'))
  rintro ⟨a,b⟩
  rw [sumTensorComparison_ι_assoc]
  simp only [Category.assoc, additiveEvaluation_component, sumTensorComparison_π]
  rw [← Category.assoc (T ((E).map f) ((E).map g)), ← familyTensorMap_comp,
    ← Category.assoc, ← familyTensorMap_comp]
  simp only [additiveEvaluation_component]
  exact fixedTensorIso_natural I χ hτ (f i a) (g j b)

end TYSemigroups.Diagram
