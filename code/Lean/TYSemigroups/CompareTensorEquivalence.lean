import TYSemigroups.InduceJuxtaposition

/-! Transfer coherence to a specified tensor bifunctor on the target of an
equivalence. The inverse tensorator uses the comparison on images and the
counit at arbitrary objects. -/

open CategoryTheory
open scoped MonoidalCategory

namespace TYSemigroups.CompareTensorEquivalence

variable {C P : Type*} [Category C] [Category P] [MonoidalCategory C]
    (e : C ≌ P) (B : P → P → P)
    (b : ∀ {X Y X' Y'}, (X ⟶ X') → (Y ⟶ Y') → (B X Y ⟶ B X' Y'))
    (bid : ∀ X Y, b (𝟙 X) (𝟙 Y) = 𝟙 (B X Y))
    (bc : ∀ {X Y X' Y' X'' Y''} (f : X ⟶ X') (g : Y ⟶ Y') (h : X' ⟶ X'') (i : Y' ⟶ Y''),
      b (f ≫ h) (g ≫ i) = b f g ≫ b h i)
    (κ : ∀ X Y, B (e.functor.obj X) (e.functor.obj Y) ≅ e.functor.obj (X ⊗ Y))
    (κnat : ∀ {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
      b (e.functor.map f) (e.functor.map g) ≫ (κ X' Y').hom =
        (κ X Y).hom ≫ e.functor.map (f ⊗ g))

private def binaryIso {X Y X' Y'} (i : X ≅ X') (j : Y ≅ Y') : B X Y ≅ B X' Y' where
  hom := b i.hom j.hom
  inv := b i.inv j.inv
  hom_inv_id := by rw [← bc, i.hom_inv_id, j.hom_inv_id, bid]
  inv_hom_id := by rw [← bc, i.inv_hom_id, j.inv_hom_id, bid]

private def targetIso (X Y : P) :
    e.functor.obj (e.inverse.obj X ⊗ e.inverse.obj Y) ≅ B X Y :=
  (κ _ _).symm ≪≫ binaryIso B b bid bc (e.counitIso.app X) (e.counitIso.app Y)

include κnat in
private theorem comparison_inv_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    e.functor.map (f ⊗ g) ≫ (κ _ _).inv =
      (κ _ _).inv ≫ b (e.functor.map f) (e.functor.map g) := by
  apply (cancel_epi (κ X Y).hom).1
  rw [← Category.assoc, ← κnat, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

include κnat in
private theorem targetIso_natural {X Y X' Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
    e.functor.map (e.inverse.map f ⊗ e.inverse.map g) ≫ (targetIso e B b bid bc κ X' Y').hom =
    (targetIso e B b bid bc κ X Y).hom ≫ b f g := by
  simp only [targetIso, Iso.trans_hom, Iso.symm_hom, binaryIso, Category.assoc]
  rw [← Category.assoc, comparison_inv_natural e B b κ κnat, Category.assoc, ← bc, ← bc]
  congr 2 <;> exact e.counit.naturality _

/-- The tensorator of the inverse on arbitrary target objects. -/
def inverseTensorIso (X Y : P) :
    e.inverse.obj X ⊗ e.inverse.obj Y ≅ e.inverse.obj (B X Y) :=
  e.unitIso.app _ ≪≫ e.inverse.mapIso (targetIso e B b bid bc κ X Y)

include κnat in
private theorem inverseTensorIso_natural {X Y X' Y' : P} (f : X ⟶ X') (g : Y ⟶ Y') :
    (inverseTensorIso e B b bid bc κ X Y).hom ≫ e.inverse.map (b f g) =
      (e.inverse.map f ⊗ e.inverse.map g) ≫ (inverseTensorIso e B b bid bc κ X' Y').hom := by
  simp only [inverseTensorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp, ← targetIso_natural e B b bid bc κ κnat, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (e.unit.naturality _).symm

/-- The tensor on the target has precisely the supplied objects and maps. -/
noncomputable def category : MonoidalCategory P :=
  juxtapositionMonoidalCategory e.inverse B b (e.functor.obj (𝟙_ C))
    (e.unitIso.app _) (inverseTensorIso e B b bid bc κ)
    (inverseTensorIso_natural e B b bid bc κ κnat)

noncomputable def inverseMonoidal :
    letI := category e B b bid bc κ κnat
    e.inverse.Monoidal :=
  juxtapositionFunctorMonoidal e.inverse B b (e.functor.obj (𝟙_ C))
    (e.unitIso.app _) (inverseTensorIso e B b bid bc κ)
    (inverseTensorIso_natural e B b bid bc κ κnat)

noncomputable def forwardMonoidal :
    letI := category e B b bid bc κ κnat
    e.functor.Monoidal := by
  letI := category e B b bid bc κ κnat
  letI := inverseMonoidal e B b bid bc κ κnat
  exact e.symm.inverseMonoidal

/-- On objects already in the image the forward tensorator is exactly the
given comparison, including its choice of coordinates. -/
theorem forward_tensor (X Y : C) :
    letI := category e B b bid bc κ κnat
    letI := forwardMonoidal e B b bid bc κ κnat
    Functor.LaxMonoidal.μ e.functor X Y = (κ X Y).hom := by
  letI := category e B b bid bc κ κnat
  let ν := inverseTensorIso e B b bid bc κ (e.functor.obj X) (e.functor.obj Y)
  change e.symm.toAdjunction.homEquiv _ _
    (ν.inv ≫ (e.unitInv.app X ⊗ e.unitInv.app Y)) = (κ X Y).hom
  apply (e.symm.toAdjunction.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  change ν.inv ≫ (e.unitInv.app X ⊗ e.unitInv.app Y) =
    e.inverse.map (κ X Y).hom ≫ e.unitInv.app (X ⊗ Y)
  apply (cancel_epi ν.hom).mp
  rw [Iso.hom_inv_id_assoc]
  dsimp only [ν, inverseTensorIso, Iso.trans_hom, Functor.mapIso_hom, targetIso,
    Iso.symm_hom, binaryIso, Iso.app_hom]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  change _ = e.unit.app _ ≫ e.inverse.map
    ((κ _ _).inv ≫ b (e.counit.app _) (e.counit.app _) ≫ (κ X Y).hom) ≫ _
  rw [e.counit_app_functor, e.counit_app_functor]
  have h := κnat (e.unitInv.app X) (e.unitInv.app Y)
  dsimp only [Functor.comp_obj, Functor.id_obj] at h
  rw [h, Iso.inv_hom_id_assoc, e.unitInv_naturality]
  simp

/-- The target unit is the image of the original unit, so the unit map of
the forward equivalence is its identity. -/
theorem forward_unit :
    letI := category e B b bid bc κ κnat
    letI := forwardMonoidal e B b bid bc κ κnat
    Functor.LaxMonoidal.ε e.functor = 𝟙 (e.functor.obj (𝟙_ C)) := by
  letI := category e B b bid bc κ κnat
  change e.counitInv.app _ ≫ e.functor.map (e.unitInv.app _) = _
  exact e.counitInv_functor_comp _

end TYSemigroups.CompareTensorEquivalence
