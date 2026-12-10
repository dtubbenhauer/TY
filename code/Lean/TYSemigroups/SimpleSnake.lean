import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Recognizing a duality from one nonzero snake

Sliding the partial snake around its cup shows that the two simple-object
snake scalars coincide. Rescaling the cap then gives both exact-pairing laws. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.SimpleSnake
variable {C k : Type*} [Category C] [MonoidalCategory C] {X Y : C}
def left (b : 𝟙_ C ⟶ X ⊗ Y) (d : Y ⊗ X ⟶ 𝟙_ C) : X ⟶ X :=
  (λ_ X).inv ≫ b ▷ X ≫ (α_ X Y X).hom ≫ X ◁ d ≫ (ρ_ X).hom
def right (b : 𝟙_ C ⟶ X ⊗ Y) (d : Y ⊗ X ⟶ 𝟙_ C) : Y ⟶ Y :=
  (ρ_ Y).inv ≫ Y ◁ b ≫ (α_ Y X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom

theorem slide (b : 𝟙_ C ⟶ X ⊗ Y) (d : Y ⊗ X ⟶ 𝟙_ C) :
    b ≫ left b d ▷ Y = b ≫ X ◁ right b d := by
  let mid := (α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv ≫ X ◁ (d ▷ Y) ≫ X ◁ (λ_ Y).hom
  calc
    _ = (b ≫ (λ_ (X⊗Y)).inv ≫ b ▷ (X⊗Y)) ≫ mid := by
      dsimp only [left,mid]
      monoidal
    _ = ((λ_ (𝟙_ C)).inv ≫ tensorHom b b) ≫ mid := by
      rw [tensorHom_def', ← leftUnitor_inv_naturality_assoc]
    _ = (b ≫ (ρ_ (X⊗Y)).inv ≫ (X⊗Y) ◁ b) ≫ mid := by
      rw [tensorHom_def, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
    _ = _ := by dsimp only [right,mid]; monoidal

variable [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [Limits.HasKernels C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [Simple X] [Simple Y] [FiniteDimensional k (X ⟶ X)] [FiniteDimensional k (Y ⟶ Y)]

include k in
/-- On simple objects the two snake maps have the same scalar. A nonzero
snake can always be normalized to an exact dual pairing. -/
theorem exactPair_of_nonzero (b : 𝟙_ C ⟶ X ⊗ Y) (d : Y ⊗ X ⟶ 𝟙_ C)
    (hn : left b d ≠ 0) : Nonempty (ExactPairing X Y) := by
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k (left b d)
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k (right b d)
  have hb : b ≠ 0 := by intro h; apply hn; simp [left,h]
  have ha0 : a ≠ 0 := by intro h; apply hn; simp [← ha,h]
  have eq : a=z := by
    apply smul_left_injective k hb
    have law := slide b d
    rw [← ha, ← hz] at law
    simpa only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Category.comp_id] using law
  subst z
  refine ⟨⟨b,a⁻¹ • d,?_,?_⟩⟩
  · have H := congrArg (fun f => (ρ_ Y).hom ≫ f ≫ (λ_ Y).inv) hz
    simp only [right,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,
      Linear.comp_smul,Linear.smul_comp, Category.id_comp] at H
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, ← H,smul_smul,inv_mul_cancel₀ ha0,one_smul]
  · have H := congrArg (fun f => (λ_ X).hom ≫ f ≫ (ρ_ X).inv) ha
    simp only [left,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,
      Linear.comp_smul,Linear.smul_comp, Category.id_comp] at H
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← H, smul_smul,inv_mul_cancel₀ ha0,one_smul]


include k in
/-- Nonvanishing of a fusion-coordinate overlap is enough, even if the
chosen multiplication isomorphisms are scaled differently from the unitors. -/
theorem exactPair_of_overlap {J : C} (u : 𝟙_ C ≅ J)
    (l : J ⊗ X ≅ X) (r : X ⊗ J ≅ X) (i : J ⟶ X ⊗ Y) (p : Y ⊗ X ⟶ J)
    (h : l.inv ≫ i ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p ≫ r.hom ≠ 0) :
    Nonempty (ExactPairing X Y) := by
  apply exactPair_of_nonzero (k:=k) (u.hom ≫ i) (p ≫ u.inv)
  intro hz
  let mid := i ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p
  let front := (λ_ X).symm ≪≫ whiskerRightIso u X
  let back := whiskerLeftIso X u.symm ≪≫ ρ_ X
  have hh : front.hom ≫ mid ≫ back.hom = 0 := by
    simpa only [left,mid,front,back,Iso.trans_hom,Iso.symm_hom,
      whiskerRightIso_hom,whiskerLeftIso_hom,MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight,Category.assoc] using hz
  have hm : mid = 0 := by
    apply (cancel_epi front.hom).mp
    apply (cancel_mono back.hom).mp
    simpa using hh
  apply h
  rw [show l.inv ≫ i ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p ≫ r.hom = l.inv ≫ mid ≫ r.hom by simp [mid],hm]
  simp

end TYSemigroups.SimpleSnake
