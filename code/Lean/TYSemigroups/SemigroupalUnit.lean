import TYSemigroups.EmbeddedLocalCoherence

/-! A strong semigroupal functor between monoidal categories acquires a
unique coherent unit comparison if the image of the unit is isomorphic to the
unit. Only the tensor comparison determines the resulting unit map. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Semigroupal.Comparison

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} (M : Comparison (ofMonoidal C) (ofMonoidal D) F)
local notation "U" => F.obj (𝟙_ C)
private def leftAction (X : C) : U ⊗ F.obj X ≅ F.obj X :=
  M.μ _ _ ≪≫ F.mapIso (λ_ X)
private def rightAction (X : C) : F.obj X ⊗ U ≅ F.obj X :=
  M.μ _ _ ≪≫ F.mapIso (ρ_ X)

private theorem naturalL {X X' : C} (f : X ⟶ X') (Y : C) :
    F.map f ▷ F.obj Y ≫ (M.μ X' Y).hom = (M.μ X Y).hom ≫ F.map (f ▷ Y) := by
  have h := (M.natural f (𝟙 Y)).symm
  change (F.map f ⊗ F.map (𝟙 Y)) ≫ _ = _ ≫ F.map (f ⊗ 𝟙 Y) at h
  simpa only [F.map_id, tensorHom_id] using h

private theorem naturalR (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    F.obj X ◁ F.map g ≫ (M.μ X Y').hom = (M.μ X Y).hom ≫ F.map (X ◁ g) := by
  have h := (M.natural (𝟙 X) g).symm
  change (F.map (𝟙 X) ⊗ F.map g) ≫ _ = _ ≫ F.map (𝟙 X ⊗ g) at h
  simpa only [F.map_id, id_tensorHom] using h

private theorem middle (X Y : C) :
    (rightAction M X).hom ▷ F.obj Y =
      (α_ (F.obj X) U (F.obj Y)).hom ≫ F.obj X ◁ (leftAction M Y).hom := by
  apply (cancel_mono (M.μ X Y).hom).mp
  have associ := M.assoc X (𝟙_ C) Y
  simp only [ofMonoidal, tensorHom_id, id_tensorHom] at associ
  simp only [leftAction, rightAction, Iso.trans_hom, Functor.mapIso_hom,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, naturalL, naturalR]
  rw [← triangle X Y, Functor.map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ F.map (X ◁ (λ_ Y).hom)) associ

/-- The triangle with an arbitrary candidate unit map inserted in the middle. -/
private theorem middle_insert (e : 𝟙_ D ⟶ U) (X Y : C) :
    (F.obj X ◁ e ≫ (rightAction M X).hom) ▷ F.obj Y =
      (α_ (F.obj X) (𝟙_ D) (F.obj Y)).hom ≫
        F.obj X ◁ (e ▷ F.obj Y ≫ (leftAction M Y).hom) := by
  rw [comp_whiskerRight, middle, ← Category.assoc, associator_naturality_middle, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))

private def rightTensorIso : 𝟭 D ≅ tensorRight U :=
  (rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso e
private def leftTensorIso : 𝟭 D ≅ tensorLeft U :=
  (leftUnitorNatIso D).symm ≪≫ (tensoringLeft D).mapIso e

/-- Fix the image of the unit by requiring that its action on itself agrees
with the target's left unitor. Right tensoring with U is fully faithful. -/
noncomputable def coherentUnit : 𝟙_ D ≅ U := by
  letI := Functor.Full.of_iso (rightTensorIso e)
  letI := Functor.Faithful.of_iso (rightTensorIso e)
  exact (tensorRight U).preimageIso ((λ_ U) ≪≫ (leftAction M (𝟙_ C)).symm)

private theorem left_at_unit :
    (coherentUnit M e).hom ▷ U ≫ (leftAction M (𝟙_ C)).hom = (λ_ U).hom := by
  letI := Functor.Full.of_iso (rightTensorIso e)
  letI := Functor.Faithful.of_iso (rightTensorIso e)
  let f := (λ_ U) ≪≫ (leftAction M (𝟙_ C)).symm
  change (tensorRight U).map ((tensorRight U).preimage f.hom) ≫ _ = _
  rw [Functor.map_preimage]
  simp [f]

/-- Explicit unit coupon. Insert the object comparison on the spare right
strand, split with the inverse left action, and remove that spare strand. -/
theorem coherentUnit_hom :
    (coherentUnit M e).hom =
      (ρ_ (𝟙_ D)).inv ≫ (𝟙_ D) ◁ e.hom ≫ (λ_ U).hom ≫
        F.map (λ_ (𝟙_ C)).inv ≫ (M.μ (𝟙_ C) (𝟙_ C)).inv ≫ U ◁ e.inv ≫ (ρ_ U).hom := by
  let η := rightTensorIso e
  let a := (coherentUnit M e).hom
  have natural := η.hom.naturality a
  change a ≫ (η.app U).hom = (η.app (𝟙_ D)).hom ≫ a ▷ U at natural
  have right := ((leftAction M (𝟙_ C)).eq_comp_inv).mpr (left_at_unit M e)
  have formula : a = (η.app (𝟙_ D)).hom ≫ a ▷ U ≫ (η.app U).inv := by
    rw [← Category.assoc, ← natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [show a ▷ U = _ from right] at formula
  change a = ((ρ_ (𝟙_ D)).inv ≫ (𝟙_ D) ◁ e.hom) ≫
    ((λ_ U).hom ≫ F.map (λ_ (𝟙_ C)).inv ≫ (M.μ (𝟙_ C) (𝟙_ C)).inv) ≫
      (U ◁ e.inv ≫ (ρ_ U).hom) at formula
  simpa only [Category.assoc] using formula

private theorem right_law (X : C) :
    F.obj X ◁ (coherentUnit M e).hom ≫ (rightAction M X).hom = (ρ_ (F.obj X)).hom := by
  letI := Functor.Faithful.of_iso (rightTensorIso e)
  apply (tensorRight U).map_injective
  change _ ▷ U = _ ▷ U
  rw [middle_insert, left_at_unit, triangle]

private theorem left_law (Y : C) :
    (coherentUnit M e).hom ▷ F.obj Y ≫ (leftAction M Y).hom = (λ_ (F.obj Y)).hom := by
  letI := Functor.Faithful.of_iso (leftTensorIso e)
  apply (tensorLeft U).map_injective
  change U ◁ _ = U ◁ _
  apply (cancel_epi (α_ U (𝟙_ D) (F.obj Y)).hom).mp
  rw [← middle_insert, right_law, triangle]

/-- The extension uses the given tensorator and the unit map forced by its
action; the arbitrary object identification is not inserted as a structure field. -/
noncomputable def withUnit : F.CoreMonoidal where
  εIso := coherentUnit M e
  μIso := M.μ
  μIso_hom_natural_left := M.naturalL
  μIso_hom_natural_right X g := M.naturalR X g
  associativity X Y Z := by simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using M.assoc X Y Z
  left_unitality X := (left_law M e X).symm
  right_unitality X := (right_law M e X).symm

/-- A proposed unit morphism must be this one as soon as its left-unit
square commutes at the source unit. -/
theorem unit_unique (a : 𝟙_ D ⟶ U)
    (h : a ▷ U ≫ (M.μ (𝟙_ C) (𝟙_ C)).hom ≫ F.map (λ_ (𝟙_ C)).hom = (λ_ U).hom) :
    a = (coherentUnit M e).hom := by
  letI := Functor.Faithful.of_iso (rightTensorIso e)
  apply (tensorRight U).map_injective
  apply (cancel_mono (leftAction M (𝟙_ C)).hom).mp
  exact h.trans (left_at_unit M e).symm

end TYSemigroups.Semigroupal.Comparison
