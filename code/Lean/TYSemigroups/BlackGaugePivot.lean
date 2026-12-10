import TYSemigroups.BlackGaugePivotSupport
import TYSemigroups.BlackGaugeDoubleTurn
import TYSemigroups.PivotalChannelTest
import TYSemigroups.SphericalReduction

/-! The homogeneous pivotal components extend over all matrices. The
identification with the categorical bidual uses both exact pairings. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Duality
noncomputable section

private theorem line_natural {G k : Type*} [Field k] {F : Space G k ⥤ Space G k}
    [F.Additive] [F.Linear k] (i : ∀ g : G, Gauge.single g ≅ F.obj (Gauge.single g))
    (g h : G) (f : Gauge.single g ⟶ Gauge.single h) :
    f ≫ (i h).hom = (i g).hom ≫ F.map f := by
  classical
  by_cases hh : g = h
  · subst h
    obtain ⟨r,rfl⟩ := ((Gauge.one_summand_iff _).mp ⟨inferInstanceAs (Unique PUnit)⟩).2 f
    simp
  · have hz : f = 0 := by apply Mat_.hom_ext; intro a b; apply Subtype.ext; exact (f a b).property hh
    simp [hz]

variable {G k : Type*} [Group G] [Field k] (ω : G → G → G → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "V" => Space G k
local notation "L" => Gauge.single (k := k)
local notation "R" => resolution (S := G) (k := k)

def unitMutual (g : Gˣ) : letI := monoidal ω hω hn; Pivotal.Mutual V := by
  letI := monoidal ω hω hn
  exact ⟨L (g:G),L (↑g⁻¹:G), exactPair ω hω hn g, exactPair ω hω hn g⁻¹⟩

/-- Identifying the chosen rigid-category bidual by isomorphism is necessary
even though the two specified inverse labels agree definitionally. -/
def unitBidual (g : G) :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    L g ≅ (Pivotal.doubleDual V).obj (L g) := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  exact pivotComponent ω (toUnits g) ≪≫ (unitMutual ω hω hn (toUnits g)).comparison

/-- The natural isomorphism on arbitrary finite sums, with its specified
double dual and its components on the lines. -/
def unitGroupPivotNat :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    𝟭 V ≅ Pivotal.doubleDual V := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  letI := monoidalPreadditive ω hω hn
  letI := monoidalLinear ω hω hn
  exact Pivotal.Resolution.extendIso R (unitBidual ω hω hn) (line_natural _)

theorem unitGroupPivotNat_app (g : G) :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    (unitGroupPivotNat ω hω hn).app (L g) = unitBidual ω hω hn g := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  letI := monoidalPreadditive ω hω hn
  letI := monoidalLinear ω hω hn
  exact Pivotal.Resolution.extendIso_simple _ _ _ _

private theorem hom_scaled (g : Gˣ) : (pivotComponent ω g).hom =
    ((epsilon ω g)⁻¹ : kˣ).val • 𝟙 (L (g:G)) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  apply Subtype.ext
  change ↑((epsilon ω g)⁻¹) = (↑((epsilon ω g)⁻¹):k) * ((𝟙 (L (g:G))) PUnit.unit PUnit.unit).val
  simp

private theorem inv_scaled (g : Gˣ) : (pivotComponent ω g).inv =
    (epsilon ω g : k) • 𝟙 (L (g:G)) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  apply Subtype.ext
  change ↑(((epsilon ω g)⁻¹)⁻¹) = (epsilon ω g : k) * ((𝟙 (L (g:G))) PUnit.unit PUnit.unit).val
  simp

/-- Both closed dimensions of a homogeneous line are 1 for the transported
component of this natural isomorphism. -/
theorem unitGroupPivot_dimensions (g : G) :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    let i := (unitGroupPivotNat ω hω hn).app (L g)
    PivotalTrace.right i (𝟙 _) = 𝟙 (𝟙_ V) ∧ PivotalTrace.left i (𝟙 _) = 𝟙 (𝟙_ V) := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  letI := monoidalPreadditive ω hω hn
  letI := monoidalLinear ω hω hn
  let a := toUnits g
  let p := exactPair ω hω hn a
  let q := exactPair ω hω hn a⁻¹
  dsimp only
  rw [unitGroupPivotNat_app]
  have hi : unitBidual ω hω hn g = PivotalTrace.scaledIso (epsilon ω a)⁻¹ (PivotalTrace.pairBidual p q) := by
    apply Iso.ext
    change (pivotComponent ω a).hom ≫ (unitMutual ω hω hn a).comparison.hom = _
    rw [Pivotal.Mutual.comparison_eq, hom_scaled]
    simp [PivotalTrace.scaledIso, p, q, unitMutual]
  rw [hi, PivotalTrace.right_scaled_id, PivotalTrace.left_scaled_id]
  have h := unitLine_closures ω hω hn a
  rw [hom_scaled, inv_scaled] at h
  have wh : L (↑a⁻¹:G) ◁ 𝟙 (L (a:G)) = 𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
  have hi : 𝟙 (L (↑a⁻¹:G) ⊗ L (a:G)) ≫ p.evaluation' = p.evaluation' := Category.id_comp _
  simpa [wh,hi,p,q] using h

/-- Sphericity on every endomorphism, reducing its linear trace to its
diagonal homogeneous blocks. -/
theorem unitGroupPivot_spherical (M : V) :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    PivotalTrace.SphericalAt (unitGroupPivotNat ω hω hn) M := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  letI := monoidalPreadditive ω hω hn
  letI := monoidalLinear ω hω hn
  let j := unitGroupPivotNat ω hω hn
  let r := R M
  exact PivotalTrace.sphericalAt_of_resolution k j _ r.proj r.incl r.complete
    fun i => PivotalTrace.sphericalAt_of_scalar_end k j _
      ((Gauge.one_summand_iff _).mp ⟨inferInstanceAs (Unique PUnit)⟩).2
      ((unitGroupPivot_dimensions ω hω hn _).1.trans (unitGroupPivot_dimensions ω hω hn _).2.symm)
private def compare {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (P : Pivotal.PairedTriple C) :=
  Pivotal.PairedTriple.mapIso P (Pivotal.PairedTriple.chosen P.base) (Iso.refl _)

private theorem transport_merge {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (P Q T : Pivotal.PairedTriple C) (f : P.base ⊗ Q.base ⟶ T.base) :
    ((compare P).hom ⊗ (compare Q).hom) ≫ (Pivotal.tensorComparison P.base Q.base).hom ≫
      (Pivotal.doubleDual C).map f =
      Pivotal.PairedTriple.map (P.tensor Q) T f ≫ (compare T).hom := by
  simp only [compare, Pivotal.map_chosen, Pivotal.tensorComparison, Pivotal.PairedTriple.mapIso,
    Iso.refl_hom, ← Pivotal.PairedTriple.map_tensor, ← Pivotal.PairedTriple.map_comp,
    tensor_id, Category.comp_id, Category.id_comp]
  exact congrArg (Pivotal.PairedTriple.map (P.tensor Q) (Pivotal.PairedTriple.chosen T.base)) (Category.id_comp f)

set_option maxHeartbeats 1200000 in
/-- Proposition 2F.6. The given pivotal components on the unit group satisfy
both monoidal laws on every finite sum. -/
def unitGroupPivot :
    letI := monoidal ω hω hn
    letI := groupRigid ω hω hn
    Pivotal.Structure V := by
  letI := monoidal ω hω hn
  letI := groupRigid ω hω hn
  letI := monoidalPreadditive ω hω hn
  let j := unitGroupPivotNat ω hω hn
  refine ⟨j, Pivotal.monoidal_of_tensor_on_simples R j ?_⟩
  intro g h
  let a := toUnits g
  let b := toUnits h
  let f := merge ω hω hn g h
  letI : IsIso f := merge_isIso ω hω hn g h
  apply (cancel_mono ((Pivotal.doubleDual V).map f)).mp
  rw [← j.hom.naturality]
  change f ≫ ((unitGroupPivotNat ω hω hn).app (L (g*h))).hom =
     ((((unitGroupPivotNat ω hω hn).app (L g)).hom ⊗ ((unitGroupPivotNat ω hω hn).app (L h)).hom) ≫
        (Pivotal.tensorComparison (L g) (L h)).hom) ≫ _
  simp only [unitGroupPivotNat_app, unitBidual, Iso.trans_hom, tensor_comp, Category.assoc]
  let t := unitTriple ω hω hn
  have eqn := transport_merge (t a) (t b) (t (a*b)) f
  change f ≫ (pivotComponent ω (toUnits (g*h))).hom ≫ (compare (t (toUnits (g*h)))).hom =
    ((pivotComponent ω a).hom ⊗ (pivotComponent ω b).hom) ≫
    ((compare (t a)).hom ⊗ (compare (t b)).hom) ≫
    (Pivotal.tensorComparison (t a).base (t b).base).hom ≫ (Pivotal.doubleDual V).map f
  have z : ((pivotComponent ω a).hom ⊗ (pivotComponent ω b).hom) ≫
      ((t a).tensor (t b)).map (t (a*b)) f = f ≫ (pivotComponent ω (a*b)).hom :=
    merge_pivot ω hω hn a b
  rw [eqn, ← Category.assoc ((pivotComponent ω a).hom ⊗ (pivotComponent ω b).hom), z, Category.assoc]
  congr 1
  let w (u : Gˣ) : L (u:G) ⟶ (Pivotal.doubleDual V).obj (L (u:G)) :=
    (pivotComponent ω u).hom ≫ (compare (t u)).hom
  have hw (u v : Gˣ) (e : u = v) : HEq (w u) (w v) := by subst v; rfl
  exact eq_of_heq (hw _ _ (show toUnits (g*h) = a*b from map_mul _ _ _))

/-- The direct monoid specialization of Proposition 2F.6. Restrict the
given cocycle to the group of units, with no choice of a different cocycle. -/
theorem sphericalPivotOnUnits {S : Type*} [Monoid S] (ω : S → S → S → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω) :
    let α (a b c : Sˣ) := ω a b c
    let hα : BlackCocycle.IsCocycle α := fun a b c d => hω a b c d
    let hUnit : BlackCocycle.Normalized α :=
      ⟨fun _ _ => hn.1 _ _, fun _ _ => hn.2.1 _ _, fun _ _ => hn.2.2 _ _⟩
    letI := monoidal α hα hUnit
    letI := groupRigid α hα hUnit
    ∃ j : Pivotal.Structure (Space Sˣ k), ∀ X, PivotalTrace.SphericalAt j.val X := by
  dsimp only
  exact ⟨unitGroupPivot _ _ _, unitGroupPivot_spherical _ _ _⟩

end
end TYSemigroups.BlackGraded.Duality
