import TYSemigroups.PivotalTransport
import TYSemigroups.VertexGaugeInvariants
import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Transporting entries of actual TY associators
A linear strong monoidal functor takes the four vertex maps in a contraction
to the corresponding tensor-comparison conjugates, preserving its scalar.
The mixed entry is independent of both absorption isomorphisms.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYParameters
open VertexGauge Pivotal
noncomputable section
variable {C D k : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- Functoriality of the full contraction, with isomorphic representatives on
all boundaries. -/
theorem over_contraction {a b c u e j : C} {a' b' c' u' e' j' : D}
    (A : F.obj a ≅ a') (B : F.obj b ≅ b') (C' : F.obj c ≅ c')
    (U : F.obj u ≅ u') (E : F.obj e ≅ e') (J : F.obj j ≅ j')
    {il : u ⟶ e ⊗ c} {i : e ⟶ a ⊗ b} {p : b ⊗ c ⟶ j} {pr : a ⊗ j ⟶ u}
    {il' : u' ⟶ e' ⊗ c'} {i' : e' ⟶ a' ⊗ b'} {p' : b' ⊗ c' ⟶ j'} {pr' : a' ⊗ j' ⟶ u'}
    (hl : Over U (overTensor F E C') il il')
    (hi : Over E (overTensor F A B) i i')
    (hp : Over (overTensor F B C') J p p')
    (hr : Over (overTensor F A J) U pr pr') :
    Over U U (contraction il i p pr) (contraction il' i' p' pr') := by
  simpa only [contraction, tensorHom_id, id_tensorHom] using
    hl.comp ((hi.tensor (Over.id C')).comp ((Over.assoc A B C').comp (((Over.id A).tensor hp).comp hr)))

def imageIso {X Y : C} {X' Y' : D} (a : F.obj X ≅ X') (b : F.obj Y ≅ Y') (i : X ≅ Y) :
    X' ≅ Y' := a.symm ≪≫ F.mapIso i ≪≫ b

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem imageIso_over {X Y : C} {X' Y' : D} (a : F.obj X ≅ X') (b : F.obj Y ≅ Y') (i : X ≅ Y) :
    Over a b i.hom (imageIso F a b i).hom :=
  Over.image_over _ _ _

variable [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [F.Linear k]

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem over_scalar {X : C} {Y : D} (b : F.obj X ≅ Y) (z : k) :
    Over b b (z • 𝟙 X) (z • 𝟙 Y) := by simp [Pivotal.Over]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

omit [Preadditive C] [Preadditive D] [MonoidalPreadditive D] in
theorem over_mixed {a m b : C} {a' m' b' : D} (A : F.obj a ≅ a') (M : F.obj m ≅ m')
    (B : F.obj b ≅ b') (L : a ⊗ m ≅ m) (R : m ⊗ b ≅ m) :
    let L' := imageIso F (overTensor F A M) M L
    let R' := imageIso F (overTensor F M B) M R
    Over M M (contraction R.inv L.inv R.hom L.hom) (contraction R'.inv L'.inv R'.hom L'.hom) :=
  over_contraction F A M B M M M (imageIso_over F _ _ R).inv (imageIso_over F _ _ L).inv
    (imageIso_over F _ _ R) (imageIso_over F _ _ L)

variable [IsAlgClosed k] [HasKernels D]

omit [MonoidalCategory D] [MonoidalPreadditive D] in
/-- Any two binary isomorphisms onto a Schur simple differ by one unit,
acting inversely on their splitting maps. -/
theorem iso_ratio {X Y : D} [Simple Y] [FiniteDimensional k (Y ⟶ Y)] (g h : X ≅ Y) :
    ∃ z : kˣ, h.hom = (z:k) • g.hom ∧ h.inv = (z:k)⁻¹ • g.inv := by
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (g.inv ≫ h.hom)
  have nz : d ≠ 0 := by
    intro hz
    exact (isIso_iff_nonzero (g.inv ≫ h.hom)).mp (by infer_instance) (by simpa [hz] using hd.symm)
  have H : h.hom = d • g.hom := by
    simpa using (congrArg (fun f => g.hom ≫ f) hd).symm
  refine ⟨Units.mk0 d nz, H, ?_⟩
  apply (cancel_mono h.hom).mp
  rw [h.inv_hom_id]
  change 𝟙 Y = (d⁻¹ • g.inv) ≫ h.hom
  rw [H,Linear.smul_comp,Linear.comp_smul, g.inv_hom_id, smul_smul, inv_mul_cancel₀ nz, one_smul]

/-- Independent changes in either absorption basis leave the mixed crossing
coefficient of the associator fixed. -/
theorem mixed_independent {a m b : D} [Simple m] [FiniteDimensional k (m ⟶ m)]
    (L L' : a ⊗ m ≅ m) (R R' : m ⊗ b ≅ m) :
    contraction R'.inv L'.inv R'.hom L'.hom = contraction R.inv L.inv R.hom L.hom := by
  obtain ⟨l,lh,li⟩ := iso_ratio (k:=k) L L'
  obtain ⟨r,rh,ri⟩ := iso_ratio (k:=k) R R'
  rw [ri,li,rh,lh]
  exact mixed_contraction_invariant _ _ _ _ l r

/-- The scalar obtained on a mixed triple is invariant under a linear
strong monoidal functor and independent choice of the two vertex bases. -/
theorem mixed_scalar_transport {a m b : C} {a' m' b' : D} [Simple m']
    [FiniteDimensional k (m' ⟶ m')] (A : F.obj a ≅ a') (M : F.obj m ≅ m')
    (B : F.obj b ≅ b') (L : a ⊗ m ≅ m) (R : m ⊗ b ≅ m)
    (L' : a' ⊗ m' ≅ m') (R' : m' ⊗ b' ≅ m') {z : k}
    (hz : contraction R.inv L.inv R.hom L.hom = z • 𝟙 m) :
    contraction R'.inv L'.inv R'.hom L'.hom = z • 𝟙 m' := by
  have t := over_mixed F A M B L R
  dsimp only at t
  rw [hz] at t
  exact (mixed_independent (k:=k) _ L' _ R').trans (t.eq_target (over_scalar F M z))

end
end TYSemigroups.TYParameters
