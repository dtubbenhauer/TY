import TYSemigroups.GrothendieckSumCoordinates
import TYSemigroups.GrothendieckTYObstruction
import TYSemigroups.GrothendieckRigidSubcategory
import TYSemigroups.TYAdditiveRealization

/-! # Recognizing the semisimple full subcategory in Proposition 4E.14

After the Grothendieck equations give actual fusion decompositions, the full
subcategory of sums of simples is itself a TY realization with the ambient
tensor product. The auxiliary realization in the proof only supplies limits
and finite-dimensional Hom spaces via the additive coordinate equivalence. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity.Grothendieck
open TYChannels
noncomputable section
universe u v c d
variable {A : Type u} {k : Type v} {C : Type c}
    [Group A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [Simple (𝟙_ C)] [HasFiniteBiproducts C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mb : ∀ b, classOf (X none ⊗ X (some b)) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a)))
local notation "P" => (SumOf X : ObjectProperty C)
local notation "K" => (ObjectProperty.FullSubcategory P)
local notation "B" => simpleObject X

private def compareSums (M : Realization A k) : M.C ≌ K :=
  M.additiveCoordinates.symm.trans (sumCoordinates X labels)

private instance compareAdditive (M : Realization A k) : (compareSums X labels M).functor.Additive :=
  inferInstanceAs (M.additiveCoordinates.inverse ⋙ (sumCoordinates X labels).functor).Additive

private instance compareLinear (M : Realization A k) : (compareSums X labels M).functor.Linear k :=
  inferInstanceAs ((M.additiveCoordinates.inverse ⋙ (sumCoordinates X labels).functor).Linear k)

private def compareStrand (M : Realization A k) (a : Option A) :
    (compareSums X labels M).functor.obj (M.strand a) ≅ B a :=
  (sumCoordinates X labels).functor.mapIso
    (M.additiveCoordinates.inverse.mapIso (M.coordinates_strand a).symm ≪≫
      (M.additiveCoordinates.unitIso.app _).symm) ≪≫ sumCoordinates_line X labels a

private theorem simpleOfImage {D E : Type*} [Category D] [Category E] [Preadditive D] [Preadditive E]
    (F : D ⥤ E) [F.IsEquivalence] [F.Additive] {Y : D} (h : Simple (F.obj Y)) : Simple Y where
  mono_isIso_iff_nonzero f _ := by
    rw [← isIso_iff_of_reflects_iso f F, h.mono_isIso_iff_nonzero]
    exact not_congr (by rw [← F.map_zero]; exact F.map_injective.eq_iff)

private def underBiproduct {J : Type*} [Finite J] [HasFiniteBiproducts K] (Y : J → K) :
    (⨁ Y).obj ≅ ⨁ (fun i => (Y i).obj) := by
  classical
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let Y' (i : Fin (Fintype.card J)) := Y (e.symm i)
  exact (ObjectProperty.ι P).mapIso (biproduct.whiskerEquiv (g:=Y') e (fun j => eqToIso (by simp [Y']))) ≪≫
    (ObjectProperty.ι P).mapBiproduct Y' ≪≫ biproduct.whiskerEquiv (g:=fun i => (Y i).obj) e.symm (fun _ => Iso.refl _)

include k labels length bb bm mb mm in
/-- Proposition 4E.14. The full subcategory of finite sums of the simple
labels, with its ambient tensor, is an actual semisimple TY realization. -/
def sumRealization : Realization.{c,d} A k := by
  classical
  let M := (Realization.nonempty_iff (A:=A) (k:=k) |>.mpr
    (comm_and_order_of_grothendieck (k:=k) X labels length bb bm mb mm)).some
  let E := compareSums X labels M
  letI := sumSubcategoryMonoidal X labels length bb bm mb mm
  letI : HasFiniteProducts K := ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence (J:=Discrete (Fin n)) E.inverse⟩
  letI : HasFiniteBiproducts K := HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasEqualizers M.C := Preadditive.hasEqualizers_of_hasKernels
  letI : HasEqualizers K := Adjunction.hasLimitsOfShape_of_equivalence (J:=WalkingParallelPair) E.inverse
  have simple (a : Option A) : Simple (B a) := by
    let i := E.inverse.mapIso (compareStrand X labels M a).symm ≪≫ (E.unitIso.app _).symm
    have h : Simple (E.inverse.obj (B a)) := (Simple.iff_of_iso i).mpr (inferInstance : Simple (M.strand a))
    exact simpleOfImage E.inverse h
  have finiteHom (U V : K) : FiniteDimensional k (U ⟶ V) :=
    Module.Finite.of_injective (E.inverse.mapLinearMap k) E.inverse.map_injective
  have iso {Y : C} {a : Option A} (h : classOf Y = classOf (X a)) : Nonempty (Y ≅ X a) :=
    (factors_of_class X labels length (s := {a}) (by simpa [classSum] using h)).single_iso
  refine {
    C := K, strand := B, simple := simple, homFinite := finiteHom
    labels := fun i => labels ((ObjectProperty.ι P).mapIso i)
    unit := ObjectProperty.isoMk P (unit_of_grothendieck X labels length bb mb).some
    blackBlack := fun a b => ObjectProperty.isoMk P (iso (bb a b)).some
    blackRed := fun a => ObjectProperty.isoMk P (iso (bm a)).some
    redBlack := fun a => ObjectProperty.isoMk P (iso (mb a)).some
    redSquare := ObjectProperty.isoMk P ((redSquare_of_grothendieck X labels length bb bm mm).some ≪≫
      (underBiproduct X (fun a : A => B (some a))).symm)
    decomposes := ?_ }
  intro Y
  obtain ⟨J,hJ,t,⟨i⟩⟩ := Y.property
  let e := Fintype.equivFin J
  let s (l : Fin (Fintype.card J)) := t (e.symm l)
  refine ⟨_, s, ⟨ObjectProperty.isoMk P (i ≪≫ ?_ ≪≫ (underBiproduct X (fun l => B (s l))).symm)⟩⟩
  exact biproduct.whiskerEquiv e (fun j => eqToIso (by simp [s]))

end
end TYSemigroups.FusionSemisimplicity.Grothendieck
