import TYSemigroups.PivotalTraceTensor
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.LocalPivotalParameters

/-! An arbitrary actual pivotal structure gives a character of the fusion
ring by closing identities. Cancellation and completeness of the binary
vertices determine its values on all local simples. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open PivotalTrace

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum J χ (τ := τ)
noncomputable local instance fusionMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance fusionRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance fusionPreadd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance fusionLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

theorem simple_scalar_faithful (t : Option A) :
    Function.Injective (fun z : k => z • 𝟙 (B t)) := by
  intro a b h
  have he := congrFun (congrFun h PUnit.unit) PUnit.unit
  change a • (𝟙 (B t)) PUnit.unit PUnit.unit = b • (𝟙 (B t)) PUnit.unit PUnit.unit at he
  rw [Mat_.id_apply_self] at he
  change a • ofRaw D (Raw.id (rep (strand t))) = b • ofRaw D (Raw.id (rep (strand t))) at he
  rw [rep_strand] at he
  apply (RedCells.rootEndEquiv J χ τ H t).symm.injective
  simpa only [RedCells.rootEndEquiv_symm_apply] using he

theorem unit_scalar_faithful :
    Function.Injective (fun z : k => z • 𝟙 (𝟙_ C)) := by
  have hu : B (some 1) = 𝟙_ C := by simp [simpleSum, strandObject]; rfl
  rw [← hu]
  exact simple_scalar_faithful χ (some 1)

variable (j : LocalPivotalStructure χ (τ := τ) hn.out)

theorem pivot_scalar (t : Option A) :
    ∃ r : kˣ, j.val.app (B t) = scaledIso r (strandBidual χ H t) := by
  let s := strandBidual χ H t
  let e := j.val.app (B t) ≪≫ s.symm
  obtain ⟨a, ha⟩ := simpleEnd_isScalar χ t e.hom
  obtain ⟨b, hb⟩ := simpleEnd_isScalar χ t e.inv
  have hprod : a*b=1 := by
    apply simple_scalar_faithful χ (τ := τ) t
    calc
      _ = e.hom ≫ e.inv := by simp [ha, hb, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
      _ = _ := by simp
  use ⟨a, b, hprod, mul_comm a b ▸ hprod⟩
  apply Iso.ext
  apply (cancel_mono s.inv).mp
  change e.hom = (a • s.hom) ≫ s.inv
  simp [ha, Linear.smul_comp]

/-- Scalars obey the multiplicative fusion equations because the categorical
right dimension is multiplicative and the actual simple tensor decomposes
through its vertex projectors. -/
theorem pivotal_dimension_fusion (d : Option A → k)
    (hd : ∀ t, right (j.val.app (B t)) (𝟙 _) = d t • 𝟙 (𝟙_ C)) (x y : Option A) :
    d x * d y = ∑ o : outputs J x y, d o.val := by
  classical
  let Z : C := tensorObj (B x) (B y)
  let F := rightLinear (R := k) (j.val.app Z)
  have h (o : outputs J x y) :
      F (simpleFusionP J χ x y o ≫ simpleFusionI J χ x y o) = d o.val • 𝟙 (𝟙_ C) := by
    let p := simpleFusionP J χ (τ := τ) x y o
    let i := simpleFusionI J χ (τ := τ) x y o
    exact (right_cyclic (j.val.app Z) (j.val.app (B o.val)) p i (j.val.hom.naturality p)).trans
      ((congrArg (right (j.val.app (B o.val))) (simpleFusion_cancel J χ x y o)).trans (hd _))
  apply unit_scalar_faithful χ (τ := τ)
  calc
    _ = F (𝟙 Z) := (right_tensor_dimension j (B x) (B y) _ _ (hd x) (hd y)).symm
    _ = F (∑ o, simpleFusionP J χ x y o ≫ simpleFusionI J χ x y o) :=
      congrArg F (simpleFusion_complete J χ (τ := τ) x y).symm
    _ = _ := by rw [map_sum]; simp_rw [h]; rw [Finset.sum_smul]


/-- Necessity in (7D.2), for an arbitrary monoidal natural isomorphism to the
actual rigid double dual. No prior pivotal structure or splitting-bend
compatibility is a hypothesis. -/
theorem pivotal_strand_sign :
    ∃ ρ : Pivotal.Sign k, ∀ t, j.val.app (B t) =
      scaledIso (PivotalCharacters.colour ρ.val t) (strandBidual χ H t) := by
  classical
  choose r hr using pivot_scalar χ j
  let d : Option A → k := fun t => (r t : k) * (if t.isNone then τ⁻¹ else 1)
  have hd t : right (j.val.app (B t)) (𝟙 _) = d t • 𝟙 (𝟙_ C) := by
    rw [hr]
    have hh := (strandBidual_dimensions χ (τ := τ) t).1
    change _ = ((r t : k) * _) • 𝟙 _
    rw [← smul_smul, ← hh]
    simp [right, scaledIso]
  have f := pivotal_dimension_fusion χ j d hd
  have ht : τ ≠ 0 := by intro z; simpa [z] using hn.out
  have m : d none ≠ 0 := mul_ne_zero (r none).ne_zero (inv_ne_zero ht)
  have black (a : A) : d (some a) = 1 := by
    let o : outputs J (some a) none := ⟨none, by simp [outputs, FusionRules.simple]⟩
    letI : Unique (outputs J (some a) none) :=
      ⟨⟨o⟩, fun ⟨i, hi⟩ => by apply Subtype.ext; simpa [o, outputs, FusionRules.simple] using hi⟩
    apply mul_right_cancel₀ m
    simpa only [Fintype.sum_unique, one_mul] using f (some a) none
  have red : d none * d none = Fintype.card A := by
    rw [f, ← ThreeRedTrees.redChannels.sum_comp (fun o : outputs J none none => d o.val)]
    change ∑ a : A, d (some a) = _
    simp [black]
  have rb (a : A) : r (some a) = 1 := by
    apply Units.ext
    simpa [d] using black a
  have rs : r none ^ 2 = 1 := by
    apply Units.ext
    change (r none : k)^2 = 1
    have dm : d none * τ = (r none : k) := by simp [d, mul_assoc, ht]
    rw [← dm, mul_pow, sq (d none), red, hn.out]
  use ⟨r none, rs⟩
  intro t
  rw [hr]
  cases t with
  | none => rfl
  | some a => rw [rb]; rfl

/-- Every pivotal structure on the local additive diagram category is
spherical on every endomorphism. -/
theorem pivotal_spherical (M : C) : SphericalAt j.val M := by
  obtain ⟨ρ, h⟩ := pivotal_strand_sign χ j
  apply spherical_of_simple_dimensions
  intro t
  change right (j.val.app (B t)) _ = left (j.val.app (B t)) _
  rw [h]
  obtain ⟨hr, hl⟩ := signed_strand_dimensions χ (τ := τ) ρ t
  exact hr.trans hl.symm

end TYSemigroups.Diagram.ErasedWord
