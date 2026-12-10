import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! The global-unit condition follows from balancing and invertibility,
by applying the tensor law to two copies of the tensor unit. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups

theorem balancing_unit {C : Type*} [Category C] [MonoidalCategory C]
    (b : BraidedCategory C) (θ : 𝟭 C ≅ 𝟭 C)
    (h : ∀ X Y, θ.hom.app (X ⊗ Y) =
      (θ.hom.app X ⊗ θ.hom.app Y) ≫ (b.braiding X Y).hom ≫ (b.braiding Y X).hom) :
    θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  letI := b
  let U := 𝟙_ C
  let f : U ⟶ U := θ.hom.app U
  have sq : θ.hom.app (U ⊗ U) = f ⊗ f := by
    have cross : (b.braiding U U).hom = 𝟙 _ := by
      change (β_ (𝟙_ C) (𝟙_ C)).hom = _
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    change θ.hom.app (U ⊗ U) = (f ⊗ f)
    exact (h U U).trans (by change (f ⊗ f) ≫ _ ≫ _ = _; rw [cross, Category.id_comp, Category.comp_id])
  have nat : (ρ_ U).hom ≫ f = θ.hom.app (U ⊗ U) ≫ (ρ_ U).hom :=
    θ.hom.naturality (ρ_ U).hom
  have l : U ◁ f ≫ (ρ_ U).hom = (ρ_ U).hom ≫ f := by
    simpa only [U, unitors_equal] using leftUnitor_naturality f
  rw [sq, tensorHom_def, Category.assoc, l, ← Category.assoc, rightUnitor_naturality,
    Category.assoc] at nat
  have hf := (cancel_epi (ρ_ U).hom).mp nat
  haveI : IsIso f := (θ.app U).isIso_hom
  change f = 𝟙 U
  exact (cancel_epi f).mp (hf.symm.trans (Category.comp_id f).symm)

end TYSemigroups
