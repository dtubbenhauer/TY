import TYSemigroups.PivotalPartialTrace

/-! Closing the last leg of a binary coupon with an arbitrary spectator.
These lemmas also apply after a strong monoidal functor, where the boundary
comparisons need not be identities. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- A spectator to the left of a partial closure passes around the entire bend. -/
theorem partialClosure_whiskerLeft {X Y M N : D} (cup : 𝟙_ D ⟶ M ⊗ N)
    (cap : M ⊗ N ⟶ 𝟙_ D) (p : Y ⊗ M ⟶ Y ⊗ M) :
    partialClosure cup cap ((α_ X Y M).hom ≫ X ◁ p ≫ (α_ X Y M).inv) =
      X ◁ partialClosure cup cap p := by
  unfold partialClosure
  monoidal

variable [RightRigidCategory D] {k : Type*} [Field k] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D]
variable (j : Pivotal.Structure D)

omit [Preadditive D] in
/-- Cyclicity identifies the traces before and after a boundary isomorphism. -/
theorem right_conjugate {X Y : D} (e : X ≅ Y) (f : Y ⟶ Y) :
    right (j.val.app X) (e.hom ≫ f ≫ e.inv) = right (j.val.app Y) f := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    right_cyclic (j.val.app X) (j.val.app Y) e.hom (f ≫ e.inv) (j.val.hom.naturality e.hom)

/-- Closing a composite with the last projector, prior to division by the
dimension of the added strand. Multiplication places the projector first in
categorical composition. -/
theorem right_last {X Y M : D} (f : X ⊗ Y ⟶ X ⊗ Y) (p : Y ⊗ M ⟶ Y ⊗ M) (c : k)
    (hp : rightPartial (j.val.app M) p = c • 𝟙 Y) :
    right (j.val.app ((X ⊗ Y) ⊗ M))
        (((α_ X Y M).hom ≫ X ◁ p ≫ (α_ X Y M).inv) ≫ f ▷ M) =
      c • right (j.val.app (X ⊗ Y)) f := by
  rw [← right_rightPartial]
  let cup := η_ M (Mᘁ)
  let cap := (j.val.app M).hom ▷ Mᘁ ≫ ε_ (Mᘁ) ((Mᘁ)ᘁ)
  let q := (α_ X Y M).hom ≫ X ◁ p ≫ (α_ X Y M).inv
  have hout : partialClosure cup cap (q ≫ f ▷ M) = partialClosure cup cap q ≫ f := by
    simpa only [id_whiskerRight, Category.id_comp] using
      partial_outer cup cap (𝟙 (X ⊗ Y)) q f
  change right (j.val.app _) (partialClosure cup cap (q ≫ f ▷ M)) = _
  rw [hout, partialClosure_whiskerLeft]
  change right (j.val.app _) (X ◁ rightPartial (j.val.app M) p ≫ f) = _
  have hsc : (c • 𝟙 (X ⊗ Y)) ≫ f = c • f := by simp
  rw [hp, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, hsc]
  exact map_smul (rightLinear (R := k) (j.val.app _)) c f

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-- Transport the last-projector trace formula through genuine tensor
comparisons, including both boundary reassociations. -/
theorem right_map_last {C : Type*} [Category C] [MonoidalCategory C]
    (F : C ⥤ D) [F.Monoidal] {X M : C} (f : X ⊗ M ⟶ X ⊗ M) (p : M ⊗ M ⟶ M ⊗ M) (c : k)
    (hp : rightPartial (j.val.app (F.obj M)) (μ F M M ≫ F.map p ≫ δ F M M) =
      c • 𝟙 (F.obj M)) :
    right (j.val.app _) (F.map (((α_ X M M).hom ≫ X ◁ p ≫ (α_ X M M).inv) ≫ f ▷ M)) =
      c • right (j.val.app _) (F.map f) := by
  let t := (whiskerRightIso (μIso F X M) (F.obj M)) ≪≫ μIso F (X ⊗ M) M
  let f' := μ F X M ≫ F.map f ≫ δ F X M
  let p' := μ F M M ≫ F.map p ≫ δ F M M
  let w := ((α_ X M M).hom ≫ X ◁ p ≫ (α_ X M M).inv) ≫ f ▷ M
  have hw : t.hom ≫ F.map w ≫ t.inv =
      ((α_ (F.obj X) (F.obj M) (F.obj M)).hom ≫ F.obj X ◁ p' ≫
        (α_ (F.obj X) (F.obj M) (F.obj M)).inv) ≫ f' ▷ (F.obj M) := by
    dsimp only [t, w, p', f', Iso.trans_hom, Iso.trans_inv, μIso_hom, μIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv]
    simp only [F.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
      map_whiskerRight, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      μ_δ_assoc, μ_δ, Category.comp_id, whiskerRight_μ_δ_assoc]
  change right (j.val.app _) (F.map w) = _
  rw [← right_conjugate j t, hw, right_last j f' p' c hp]
  exact congrArg (c • ·) (right_conjugate j (μIso F X M) (F.map f))

end TYSemigroups.PivotalTrace
