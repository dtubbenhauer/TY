import TYSemigroups.Examples.F17BraidingCheck
import TYSemigroups.CategoricalRedCurl

/-! Close the actual red crossing on singleton additive objects over F₁₇,
using each of the two classified categorical pivotal structures. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Examples.F17BraidingCheck
open ComplexOrderTwo Diagram Diagram.Braiding Diagram.ErasedWord

local instance signCheckPrime : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance signCheckNormalization : Fact ((Fintype.card C₂ : K) * (3 : K)^2 = 1) := ⟨normalized⟩
local notation "C" => Mat_ (ErasedWord.Object diagrams)
noncomputable local instance signCheckMonoidal : MonoidalCategory C := additiveMonoidalCategory ideal pairing normalized
noncomputable local instance signCheckRigid : RigidCategory C := groupIdealAdditiveRigid pairing normalized
local notation "m" => simpleSum ideal pairing (τ := (3 : K)) none

/-- Right pivotal closure of the actual restricted crossing on two red summands. -/
noncomputable def categoricalCurl (ρ : Pivotal.Sign K) : m ⟶ m :=
  let j := (localPivotalEquiv pairing normalized).symm ρ
  let b := localRestrictionEquiv ideal pairing mul_comm braiding
  PivotalTrace.rightPartial (j.val.app m) (b.braiding m m).hom

theorem categoricalCurl_eq (ρ : Pivotal.Sign K) :
    categoricalCurl ρ = ((ρ.val : K) * 5) • 𝟙 m := by
  have inv : (parameters.β : K)⁻¹ = 5 := by apply inv_eq_of_mul_eq_one_right; decide
  have h := pivotalPartial_localRedCrossing ideal pairing braiding
    ((localPivotalEquiv pairing normalized).symm ρ)
  rw [Equiv.apply_symm_apply, extracted_parameters, inv] at h
  exact h

/-- For the two choices of pivot the positive curls are 5 id and 12 id. -/
theorem categorical_curl_both :
    categoricalCurl (Pivotal.plusSign K) = (5 : K) • 𝟙 m ∧
      categoricalCurl (Pivotal.minusSign K) = (12 : K) • 𝟙 m := by
  rw [categoricalCurl_eq, categoricalCurl_eq]
  rw [show (((Pivotal.plusSign K).val : K) * 5) = 5 by decide,
      show (((Pivotal.minusSign K).val : K) * 5) = 12 by decide]
  exact ⟨rfl, rfl⟩

end TYSemigroups.Examples.F17BraidingCheck
