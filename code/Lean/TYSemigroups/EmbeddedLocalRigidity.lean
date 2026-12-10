import TYSemigroups.EmbeddedLocalTensor
import TYSemigroups.LocalRigidity
import TYSemigroups.RigidImage

/-! The full local subcategory of the ambient additive diagram category.
Its objects are precisely the sums isomorphic to sums of words on the ideal
labels and the red strand. Its tensor agrees with ambient juxtaposition via
the representative comparison and its ambient unit strand is e. -/
open CategoryTheory MonoidalCategory

namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
  [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
  (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "F" => sumInclusion I χ hτ

/-- The isomorphism-closed full subcategory of local diagram sums. -/
abbrev LocalImage := (F).EssImageSubcategory

/-- Its tensor and local unit are transported from the actual group diagram
category along the fully faithful relabelling of vertices. -/
noncomputable abbrev localMonoidal : MonoidalCategory (LocalImage I χ hτ) :=
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  RigidImage.monoidal F

/-- Proposition 7A.1 inside the ambient additive diagram category, also for
semigroups without an ambient identity. -/
noncomputable def embeddedLocalRigid :
    letI := localMonoidal I χ hτ
    RigidCategory (LocalImage I χ hτ) := by
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  letI := ErasedWord.groupIdealAdditiveRigid χ hτ
  exact RigidImage.rigid F

/-- The unit of the local full subcategory is literally the singleton sum of
the ideal's identity strand in the ambient positive-word category. -/
theorem localUnit_strand :
    letI := localMonoidal I χ hτ
    (F).essImage.ι.obj (𝟙_ (LocalImage I χ hτ)) =
      (Mat_.embedding (Object D)).obj ⟨.one (some I.localUnit)⟩ := rfl

/-- The comparison for arbitrary objects of the full subcategory. It
uses ambient juxtaposition of the change-of-representative isomorphisms,
followed by the vertex comparison for the local reduced representatives. -/
noncomputable def imageTensor (X Y : LocalImage I χ hτ) :
    letI := localMonoidal I χ hτ
    sumTensorObj D X.obj Y.obj ≅ (F).essImage.ι.obj (X ⊗ Y) := by
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  let E := (F).toEssImage.asEquivalence
  let i := (F).essImage.ι.mapIso (E.counitIso.app X).symm
  let j := (F).essImage.ι.mapIso (E.counitIso.app Y).symm
  exact (sumTensorFunctor D).mapIso (i.prod j) ≪≫
    sumInclusionTensor I χ hτ (E.inverse.obj X) (E.inverse.obj Y)

/-- The ambient comparison intertwines the tensor of any two morphisms of
the full subcategory, including morphisms between arbitrary isomorphic
representatives. -/
theorem imageTensor_natural {X Y U V : LocalImage I χ hτ} (f : X ⟶ U) (g : Y ⟶ V) :
    letI := localMonoidal I χ hτ
    (imageTensor I χ hτ X Y).hom ≫ (F).essImage.ι.map (f ⊗ g) =
      sumTensorMap D ((F).essImage.ι.map f) ((F).essImage.ι.map g) ≫
        (imageTensor I χ hτ U V).hom := by
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  let E := (F).toEssImage.asEquivalence
  let κ (Z : LocalImage I χ hτ) := (F).essImage.ι.map (E.counitIso.inv.app Z)
  let M := sumInclusionTensor I χ hτ
  have natural {Z Z' : LocalImage I χ hτ} (a : Z ⟶ Z') :
      κ Z ≫ (F).map (E.inverse.map a) = (F).essImage.ι.map a ≫ κ Z' := by
    exact (E.counitIso.inv.naturality a).symm
  change (sumTensorMap D (κ X) (κ Y) ≫ (M _ _).hom) ≫
      (F).map (ErasedWord.sumTensorMap D₀ (E.inverse.map f) (E.inverse.map g)) =
    _ ≫ sumTensorMap D (κ U) (κ V) ≫ (M _ _).hom
  rw [Category.assoc, sumInclusionTensor_natural, ← Category.assoc, ← sumTensorMap_comp,
    natural, natural, sumTensorMap_comp, Category.assoc]

end TYSemigroups.Diagram.IdealRelabelling
