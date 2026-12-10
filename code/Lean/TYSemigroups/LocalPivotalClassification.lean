import TYSemigroups.LocalBasePivot
import TYSemigroups.LocalStrandClosures

/-! Proposition 7D.1 for the local additive category with its chosen diagram
duality. The domain of the equivalence is the type of all monoidal natural
isomorphisms from the identity to that double dual. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open PivotalCharacters PivotalTrace
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)

/-- Proposition 7D.1, for any normalized TY datum over a field. -/
noncomputable def localPivotalEquiv : LocalPivotalStructure χ H ≃ Pivotal.Sign k := by
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
  exact localPivotalEquivOfBase χ (localBasePivot χ H)

theorem localPivotalEquiv_app (j : LocalPivotalStructure χ H) (t : Option A) :
    j.val.app (B t) = scaledIso (colour (localPivotalEquiv χ H j).val t) (strandBidual χ H t) := by
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
  rw [← localBasePivot_app χ H t]
  exact localPivotalEquivOfBase_app χ _ j t

theorem localPivotal_count : Nat.card (LocalPivotalStructure χ H) =
    if ringChar k = 2 then 1 else 2 :=
  (Nat.card_congr (localPivotalEquiv χ H)).trans (Pivotal.card_sign k)

theorem localPivotalEquiv_symm_iso (ρ : Pivotal.Sign k) :
    letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
    ((localPivotalEquiv χ H).symm ρ).val = strandPivotIso χ (τ := τ) ρ := rfl

theorem localPivotal_dimensions (j : LocalPivotalStructure χ H) (t : Option A) :
    letI := additiveMonoidalCategory J χ H
    letI := groupIdealAdditiveRigid χ H
    let ρ := localPivotalEquiv χ H j
    let d := if t.isNone then Pivotal.redDimension ρ τ else 1
    right (j.val.app (B t)) (𝟙 _) = d • 𝟙 (𝟙_ C) ∧
    left (j.val.app (B t)) (𝟙 _) = d • 𝟙 (𝟙_ C) := by
  letI := additiveMonoidalCategory J χ H
  letI := groupIdealAdditiveRigid χ H
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
  rw [localPivotalEquiv_app]
  exact signed_strand_dimensions χ _ t

/-- All endomorphisms of all local additive objects have equal left and right traces. -/
theorem localPivotal_spherical (j : LocalPivotalStructure χ H) {M : C} (f : M ⟶ M) :
    letI := additiveMonoidalCategory J χ H
    letI := groupIdealAdditiveRigid χ H
    right (j.val.app M) f = left (j.val.app M) f := by
  letI := additiveMonoidalCategory J χ H
  letI := groupIdealAdditiveRigid χ H
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
  refine spherical_of_simple_dimensions χ j.val (fun t => ?_) M f
  obtain ⟨hr,hl⟩ := localPivotal_dimensions χ H j t
  exact hr.trans hl.symm

end TYSemigroups.Diagram.ErasedWord
