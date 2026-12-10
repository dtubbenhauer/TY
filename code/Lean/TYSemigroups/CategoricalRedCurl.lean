import TYSemigroups.PositiveRedCurl
import TYSemigroups.DrinfeldCrossingEntry
import TYSemigroups.BalanceRestrictionWeights

/-! The positive curl for the categorical right partial trace, using the
literal crossing of the restricted braiding on two singleton red sums. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {k C : Type*} [Field k] [Category C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Closing the right boundary with a chosen bidual component is linear in
the entire coupon. -/
def rightPartialLinear {X Y : C} (j : Y ≅ (Yᘁ)ᘁ) : (X ⊗ Y ⟶ X ⊗ Y) →ₗ[k] (X ⟶ X) where
  toFun := rightPartial j
  map_add' _ _ := by simp [rightPartial, partialClosure, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' _ _ := by simp [rightPartial, partialClosure, Linear.comp_smul, Linear.smul_comp]

end TYSemigroups.PivotalTrace

namespace TYSemigroups.Diagram.ErasedWord
open Braiding ThreeRedTrees PivotalTrace

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D₀)
local notation "m" => simpleSum J χ (τ := τ) none
local notation "e₂" => pairingBoundary J χ (τ := τ) none none
noncomputable local instance categoricalCurlMonoidal : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance categoricalCurlRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance categoricalCurlPreadditive : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance categoricalCurlLinear : MonoidalLinear k C := additiveMonoidalLinear J χ H

/-- Conjugation on endomorphisms with the boundary on the left in traversal order. -/
private def wrapEnd {K : Type*} [Category K] [Preadditive K] [CategoryTheory.Linear k K]
    {X Y : K} (e : X ≅ Y) : (Y ⟶ Y) →ₗ[k] (X ⟶ X) where
  toFun f := e.hom ≫ f ≫ e.inv
  map_add' f g := by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by simp [Linear.smul_comp, Linear.comp_smul]

private noncomputable abbrev redPairWord : Object D₀ := ⟨strand (none : Option A) ++ strand none⟩

/-- Identify a coupon on the actual positive pair with one on the local
erased pair by the cup/cap-free boundary comparison. -/
private noncomputable def wrapWord : RedSites.B D₀ 0 →ₗ[k] (redPairWord χ (τ := τ) ⟶ redPairWord χ) :=
  wrapEnd (k := k) e₂

/-- There is a single outside matrix entry on the tensor of two singleton sums. -/
private noncomputable def liftEntry :
    (redPairWord χ (τ := τ) ⟶ redPairWord χ) →ₗ[k] (m ⊗ m ⟶ m ⊗ m) where
  toFun f := fun _ _ => f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def singletonRedCoupon : RedSites.B D₀ 0 →ₗ[k] (m ⊗ m ⟶ m ⊗ m) :=
  (liftEntry χ).comp (wrapWord χ)

set_option maxHeartbeats 1800000 in
private theorem singletonRedCoupon_projector (a : A) :
    singletonRedCoupon χ (τ := τ) (RedSites.binary D₀ a) =
      simpleFusionP J χ none none (redChannels a) ≫ simpleFusionI J χ none none (redChannels a) := by
  classical
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
  simp only [simpleFusionP, simpleFusionI, Mat_.comp_apply]
  change _ = ∑ j : PUnit, _
  rw [Fintype.sum_subsingleton _ PUnit.unit]
  change _ = (∑ j : PUnit, _) ≫ ∑ j : PUnit, _
  rw [Fintype.sum_subsingleton _ PUnit.unit, Fintype.sum_subsingleton _ PUnit.unit]
  simp only [pairSingletonIso, permuteIso, permuteMap, dif_pos rfl, eqToHom_refl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  split_ifs <;> try { exfalso; apply_assumption; rfl }
  simp only [Category.id_comp, Category.comp_id]
  let o := redChannels (I := J) a
  let T := pos D₀ (Word.one o.val)
  let p : pos D₀ pair ⟶ T := ofRaw D₀ (.proj none none o)
  let i : T ⟶ pos D₀ pair := ofRaw D₀ (.incl none none o)
  let h := congrArg (pos D₀) (rep_strand o.val)
  change (e₂).hom ≫ (p ≫ i) ≫ (e₂).inv =
    ((e₂).hom ≫ p ≫ eqToHom h.symm) ≫ (eqToHom h ≫ i ≫ (e₂).inv) ≫ 𝟙 _
  simp only [Category.comp_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The actual categorical closure for every pivotal structure and every
ambient braiding, including a proper group ideal in a nonunital semigroup. -/
theorem pivotalPartial_localRedCrossing (c : (additiveSemigroupal D).Braiding)
    (j : LocalPivotalStructure χ H) :
    rightPartial (j.val.app m) (((localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c).braiding m m).hom) =
      (((localPivotalEquiv χ H j).val : k) * ((parametersOfDiagram I χ H c).β : k)⁻¹) • 𝟙 m := by
  let hc := commutative_of_braiding I χ H c
  let ha := exponent_two_of_braiding I χ H c
  let t := restrictionEquiv I χ H hc c
  let p := parametersOfDiagram I χ H c
  let ρ := localPivotalEquiv χ H j
  have hp : parametersOfDiagram J χ H t = p := by
    change diagramBraidingEquiv J χ H mul_comm ha (restrictionEquiv I χ H hc c) =
      diagramBraidingEquiv I χ H hc ha c
    simp [restrictionEquiv, ha]
  have cross : ((localRestrictionEquiv I χ hc c).braiding m m).hom =
      singletonRedCoupon χ (redCrossing J χ t) := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    exact Drinfeld.reduced_crossing_entry I χ c none none
  let tr := rightPartialLinear (k := k) (X := m) (j.val.app m)
  change tr _ = _
  rw [cross, redCrossing_eq_sum J χ H t, hp, map_sum, map_sum]
  simp only [map_smul, singletonRedCoupon_projector]
  have trace (a : A) : tr (simpleFusionP J χ none none (redChannels a) ≫
      simpleFusionI J χ none none (redChannels a)) = ((ρ.val : k) * τ⁻¹)⁻¹ • 𝟙 m :=
    pivotalPartial_channel χ j (redChannels a)
  simp only [trace, smul_smul, ← Finset.sum_smul]
  rw [positiveCurl_sum χ _ ha H ρ]

/-- For the pivotal sign belonging to a fixed balancing, the positive curl
is its actual restricted twist on the red singleton. -/
theorem pivotalPartial_redCrossing_eq_twist (c : (additiveSemigroupal D).Braiding)
    (θ : Semigroupal.Balance c) :
    let hc := commutative_of_braiding I χ H c
    let j := (localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)
    rightPartial (j.val.app m) (((localRestrictionEquiv I χ hc c).braiding m m).hom) =
      (restrictBalance I χ hc c θ).val.hom.app m := by
  dsimp only
  rw [pivotalPartial_localRedCrossing, Equiv.apply_symm_apply, restrictBalance_simple]
  rfl

/-- Include the categorical curl in the ambient additive diagram category.
It is the ambient balancing on the included red strand, also for a proper
ideal of a semigroup without a global unit. -/
theorem ambient_pivotalPartial_redCrossing (c : (additiveSemigroupal D).Braiding)
    (θ : Semigroupal.Balance c) :
    let G := IdealRelabelling.sumInclusion I χ H
    let hc := commutative_of_braiding I χ H c
    let j := (localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)
    G.map (rightPartial (j.val.app m) (((localRestrictionEquiv I χ hc c).braiding m m).hom)) =
      θ.val.hom.app (G.obj m) := by
  dsimp only
  rw [pivotalPartial_redCrossing_eq_twist]
  exact restrictTwistIso_app I χ _ _

end TYSemigroups.Diagram.ErasedWord
