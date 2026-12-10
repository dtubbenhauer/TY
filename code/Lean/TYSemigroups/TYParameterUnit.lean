import TYSemigroups.TYParameterTransport

/-! # The three-red unit coefficient is invariant
The unique unit summand in a red square allows a change of its inclusion
and projection only by reciprocal factors. The monoidal unit axioms fix the
other two vertices of the contraction.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYParameters
open VertexGauge Pivotal
noncomputable section
variable {D k J : Type*} [Category D] [Preadditive D] [Field k] [Linear k D] [HasKernels D]
    [IsAlgClosed k] (X : J → D) [HasBiproduct X] [∀ a, Simple (X a)]
    [∀ a, FiniteDimensional k (X a ⟶ X a)] (sep : ∀ {a b}, (X a ≅ X b) → a=b)

include sep in
omit [HasBiproduct X] in
private theorem other_zero {a b : J} (h : a ≠ b) (f : X a ⟶ X b) : f = 0 := by
  by_contra hn
  letI := isIso_of_hom_simple hn
  exact h (sep (asIso f))

include sep in
private theorem projection_scalar (a : J) (g : (⨁ X) ⟶ X a) : ∃ z : k, g = z • biproduct.π X a := by
  classical
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (biproduct.ι X a ≫ g)
  refine ⟨d, biproduct.hom_ext' _ _ fun b => ?_⟩
  by_cases h : b = a
  · subst b; simpa using hd.symm
  · simp [other_zero X (@sep) h (biproduct.ι X b ≫ g), biproduct.ι_π_ne X h]

include sep in
private theorem inclusion_scalar (a : J) (g : X a ⟶ ⨁ X) : ∃ z : k, g = z • biproduct.ι X a := by
  classical
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (g ≫ biproduct.π X a)
  refine ⟨d, biproduct.hom_ext _ _ fun b => ?_⟩
  by_cases h : b = a
  · subst b; simpa using hd.symm
  · simp [other_zero X (@sep) (Ne.symm h) (g ≫ biproduct.π X b), biproduct.ι_π_ne X (Ne.symm h)]

include sep in
/-- A split pair into and out of a labelled summand of a multiplicity-one
biproduct is forced to be a reciprocal rescaling of that summand's vertices. -/
theorem split_pair_ratio {W : D} (s : W ≅ ⨁ X) (a : J) (i : X a ⟶ W) (p : W ⟶ X a)
    (hi : i ≫ p = 𝟙 _) : ∃ z : kˣ,
      i = (z:k)⁻¹ • (biproduct.ι X a ≫ s.inv) ∧ p = (z:k) • (s.hom ≫ biproduct.π X a) := by
  obtain ⟨t,hi'⟩ := inclusion_scalar (k:=k) X (@sep) a (i ≫ s.hom)
  obtain ⟨r,hp'⟩ := projection_scalar (k:=k) X (@sep) a (s.inv ≫ p)
  have H : i = t • (biproduct.ι X a ≫ s.inv) := by simpa using congrArg (· ≫ s.inv) hi'
  have P : p = r • (s.hom ≫ biproduct.π X a) := by simpa using congrArg (s.hom ≫ ·) hp'
  have h : t * r = 1 := by
    apply smul_left_injective k (id_nonzero (X a))
    simpa [H,P,smul_smul,mul_comm] using hi
  have nz : r ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨Units.mk0 r nz, ?_, P⟩
  have t' : t = r⁻¹ := by calc
    t = t * r * r⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ nz, mul_one]
    _ = r⁻¹ := by rw [h, one_mul]
  simpa [t'] using H

variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

include k sep in
/-- The `(1,1)` entry is independent of the chosen split pair once its
two outer absorption isomorphisms are held fixed. -/
theorem unit_independent {m : D} (s : m ⊗ m ≅ ⨁ X) (a : J)
    (L : X a ⊗ m ≅ m) (R : m ⊗ X a ≅ m)
    (i : X a ⟶ m ⊗ m) (p : m ⊗ m ⟶ X a) (h : i ≫ p = 𝟙 _) :
    contraction L.inv i p R.hom =
      contraction L.inv (biproduct.ι X a ≫ s.inv) (s.hom ≫ biproduct.π X a) R.hom := by
  obtain ⟨z,h1,h2⟩ := split_pair_ratio (k:=k) X (@sep) s a i p h
  rw [h1,h2]
  simpa using contraction_rescale (k:=k) L.inv (biproduct.ι X a ≫ s.inv)
    (s.hom ≫ biproduct.π X a) R.hom z (1:kˣ) z (1:kˣ)

section Transport
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (F : C ⥤ D) [F.Monoidal] [F.Linear k]

omit [Preadditive D] [HasKernels D] [MonoidalPreadditive D] [Preadditive C] in
private theorem overRightUnitor {m : C} {m' : D} (M : F.obj m ≅ m') :
    Over (overTensor F M (Functor.Monoidal.εIso F).symm) M (ρ_ m).hom (ρ_ m').hom := by
  simp only [Pivotal.Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_inv, tensorIso_hom, Functor.Monoidal.map_rightUnitor, Category.assoc]
  rw [tensorHom_def', Category.assoc, rightUnitor_naturality]

/-- Compatibility at the object representing the unit fixes both exterior
vertices. The label isomorphism at that object is constructed from the
monoidal unit comparison rather than chosen independently. -/
def unitBoundary {U : C} {U' : D} (η : U ≅ 𝟙_ C) (θ : U' ≅ 𝟙_ D) : F.obj U ≅ U' :=
  F.mapIso η ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ θ.symm

omit [Preadditive D] [HasKernels D] [MonoidalPreadditive D] [Preadditive C] in
private theorem unitBoundary_over {U : C} {U' : D} (η : U ≅ 𝟙_ C) (θ : U' ≅ 𝟙_ D) :
    Over (unitBoundary F η θ) (Functor.Monoidal.εIso F).symm η.hom θ.hom := by
  simp [Pivotal.Over,unitBoundary]

include sep in
/-- A strong linear functor preserves the unit-channel scalar even when its
image of the chosen red-square splitting differs from the target's. -/
theorem unit_scalar_transport {m U : C} {m' : D} (M : F.obj m ≅ m') (a : J)
    (η : U ≅ 𝟙_ C) (θ : X a ≅ 𝟙_ D)
    (L : U ⊗ m ≅ m) (R : m ⊗ U ≅ m) (L' : X a ⊗ m' ≅ m') (R' : m' ⊗ X a ≅ m')
    (hL : L.hom = η.hom ▷ m ≫ (λ_ m).hom) (hR : R.hom = m ◁ η.hom ≫ (ρ_ m).hom)
    (hL' : L'.hom = θ.hom ▷ m' ≫ (λ_ m').hom) (hR' : R'.hom = m' ◁ θ.hom ≫ (ρ_ m').hom)
    (i : U ⟶ m ⊗ m) (p : m ⊗ m ⟶ U) (hi : i ≫ p = 𝟙 U)
    (s : m' ⊗ m' ≅ ⨁ X) {z : k} (hz : contraction L.inv i p R.hom = z • 𝟙 m) :
    contraction L'.inv (biproduct.ι X a ≫ s.inv) (s.hom ≫ biproduct.π X a) R'.hom = z • 𝟙 m' := by
  let d := unitBoundary F η θ
  have hd : Over d (Functor.Monoidal.εIso F).symm η.hom θ.hom := unitBoundary_over F η θ
  have hl : Over (overTensor F d M) M L.hom L'.hom := by
    rw [hL,hL']
    simpa only [tensorHom_id] using (hd.tensor (Over.id M)).comp (Over.leftUnitor M)
  have hr : Over (overTensor F M d) M R.hom R'.hom := by
    rw [hR,hR']
    simpa only [id_tensorHom] using ((Over.id M).tensor hd).comp (overRightUnitor F M)
  have hI := Over.image_over d (overTensor F M M) i
  have hP := Over.image_over (overTensor F M M) d p
  have H := hI.comp hP
  rw [hi] at H
  have eq := unit_independent (k:=k) X (@sep) s a L' R' _ _ (H.eq_target (Over.id d))
  have ov := over_contraction F M M M M d d hl.inv hI hP hr
  rw [hz] at ov
  exact eq.symm.trans (ov.eq_target (over_scalar F M z))

end Transport
end
end TYSemigroups.TYParameters
