import TYSemigroups.PivotalStrandExtension
import TYSemigroups.PivotalTensorTest
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.PivotalDoubleDual

/-! Test monoidality of the canonical local bidual map on splitting vertices. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "I" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations I χ τ))
local notation "B" => simpleSum I χ (τ := τ)
local notation "H" => hn.out
noncomputable local instance pivotAssemblyMon : MonoidalCategory C := additiveMonoidalCategory I χ H
noncomputable local instance pivotAssemblyRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance pivotAssemblyMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive I χ H
local notation "F" => Pivotal.doubleDual C
local notation "j" => strandExtension χ H

/-- A single verified double bend on each splitting generator implies the unit and
tensor laws for the extended map on all sums of words. -/
theorem monoidal_of_split_bends
    (hs : ∀ (x y : Option A) (o : outputs I x y),
      let i := simpleFusionI I χ (τ := τ) x y o
      i ≫ ((strandBidual χ H x).hom ⊗ (strandBidual χ H y).hom) ≫
        (Pivotal.tensorComparison (B x) (B y)).hom =
        (strandBidual χ H o.val).hom ≫ (F).map i) : NatTrans.IsMonoidal (j).hom := by
  apply Pivotal.monoidal_of_tensor_on_simples (simpleResolution χ H)
  intro x y
  have total := simpleFusion_complete I χ (τ := τ) x y
  let f := (j).hom.app (B x ⊗ B y)
  let g := ((j).hom.app (B x) ⊗ (j).hom.app (B y)) ≫ Functor.LaxMonoidal.μ F _ _
  change f = g
  have channels (o : outputs I x y) : simpleFusionI I χ (τ := τ) x y o ≫ f = simpleFusionI I χ (τ := τ) x y o ≫ g := by
    let i := simpleFusionI I χ (τ := τ) x y o
    have hj := (j).hom.naturality i
    change i ≫ (j).hom.app _ = (j).hom.app (B o.val) ≫ (F).map i at hj
    refine hj.trans ?_
    change ((j).app (B o.val)).hom ≫ (F).map i = i ≫ (((j).app (B x)).hom ⊗ ((j).app (B y)).hom) ≫ _
    rw [strandExtension_app, strandExtension_app, strandExtension_app]
    exact (hs x y o).symm
  calc
    f = (∑ o, simpleFusionP I χ (τ := τ) x y o ≫ simpleFusionI I χ (τ := τ) x y o) ≫ f := by rw [total, Category.id_comp]
    _ = (∑ o, simpleFusionP I χ (τ := τ) x y o ≫ simpleFusionI I χ (τ := τ) x y o) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, channels]
    _ = g := by rw [total, Category.id_comp]

end TYSemigroups.Diagram.ErasedWord
