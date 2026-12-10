import TYSemigroups.PositiveRedCurl
import TYSemigroups.ThreeStrandCrossings
import TYSemigroups.ComplexOrderTwoData
import TYSemigroups.PivotalSigns
import Mathlib.Algebra.Field.ZMod

/-! The order-two braided TY datum over the field with seventeen elements.
The sign at a positive crossing can be read from entries of the actual diagrams. -/

namespace TYSemigroups.Examples.F17BraidingCheck

open ComplexOrderTwo Diagram Diagram.Braiding

abbrev K := ZMod 17
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def entry (a b : C₂) : Kˣ := if a = 1 ∨ b = 1 then 1 else -1

private def character (a : C₂) : C₂ →* Kˣ where
  toFun := entry a
  map_one' := by simp [entry]
  map_mul' b c := (by decide : ∀ a b c : C₂, entry a (b*c) = entry a b * entry a c) a b c

/-- The nondegenerate symmetric bicharacter with value minus one at (g,g). -/
def pairing : TYBicharacter C₂ K where
  pairing := {
    toFun := character
    map_one' := MonoidHom.ext fun a => (by decide : ∀ a : C₂, entry 1 a = 1) a
    map_mul' := fun a b => MonoidHom.ext fun c =>
      (by decide : ∀ a b c : C₂, entry (a*b) c = entry a c * entry b c) a b c }
  symmetric a b := by change entry a b = entry b a; simp [entry, or_comm]
  nondegenerate a h := ⟨g, (by decide : ∀ a : C₂, a ≠ 1 → entry a g ≠ 1) a h⟩

theorem normalized : (Fintype.card C₂ : K) * (3 : K)^2 = 1 := by decide

private def weight (a : C₂) : Kˣ := if a = 1 then 1 else Units.mk0 4 (by decide)

def refinement : pairing.Refinement where
  q := weight
  twist := by decide

/-- Normalized parameters with q(g)=4, β=7, and τ=3. -/
def parameters : pairing.BraidingParameters (3 : K) where
  toRefinement := refinement
  β := Units.mk0 7 (by decide)
  beta_sq := by
    have h : (Finset.univ : Finset C₂) = {1,g} := by decide
    simp only [TYBicharacter.Refinement.gauss, h, Finset.sum_insert (by decide : (1:C₂) ∉ ({g} : Finset C₂)),
      Finset.sum_singleton]
    decide

private theorem beta_inverse : (parameters.β : K)⁻¹ = 5 := by
  apply inv_eq_of_mul_eq_one_right
  decide

abbrev ideal := GroupIdeal.whole C₂
abbrev diagrams := globalRelations ideal pairing (3 : K)

private theorem exponent_two : ∀ a : C₂, a*a=1 := by decide

/-- The actual braiding on finite sums of diagrams for the explicit data. -/
noncomputable def braiding : (additiveSemigroupal diagrams).Braiding :=
  (diagramBraidingEquiv ideal pairing normalized mul_comm exponent_two).symm parameters

theorem extracted_parameters : parametersOfDiagram ideal pairing normalized braiding = parameters :=
  (diagramBraidingEquiv ideal pairing normalized mul_comm exponent_two).apply_symm_apply _

/-- All four entries of the second diagram in the splitting basis. -/
theorem second_entries (a b : C₂) :
    ThreeRedTrees.endThreeEquiv ideal pairing normalized
      (ThreeRedBraid.second ideal pairing braiding) a b = if a=b then 15 else 9 := by
  rw [ThreeRedBraid.second_entry ideal pairing normalized braiding, extracted_parameters]
  simp only [div_eq_mul_inv, beta_inverse]
  exact (by decide : ∀ a b : C₂, (3 : K) * 5 * (parameters.q (a*b) : K) =
    if a=b then 15 else 9) a b

/-- From source channel 1 to target g in the actual left splitting-tree basis. -/
theorem second_off_diagonal :
    ThreeRedTrees.endThreeEquiv ideal pairing normalized
      (ThreeRedBraid.second ideal pairing braiding) g 1 = 9 := by
  rw [second_entries]
  decide

/-- Matrix entries of both three-crossing diagrams for the order-two datum. -/
theorem common_entries (a b : C₂) :
    let E := ThreeRedTrees.endThreeEquiv ideal pairing normalized
    let x := ThreeRedBraid.first ideal pairing braiding
    let y := ThreeRedBraid.second ideal pairing braiding
    let v : K := if a = g ∧ b = g then 13 else 4
    E (x*y*x) a b = v ∧ E (y*x*y) a b = v := by
  dsimp only
  have h := ThreeRedBraid.common_entry ideal pairing normalized braiding a b
  rw [extracted_parameters] at h
  have hv : ∀ a b : C₂, (3 : K) * (parameters.β : K) * pairing.value a b =
      if a = g ∧ b = g then 13 else 4 := by decide
  rw [hv] at h
  exact h

/-- Close the second strand of the actual positive crossing with the
positive pivot. The resulting coupon is five times the red identity. -/
theorem positive_curl_plus :
    PivotalClosure.partialPair ideal pairing (1 : K) (redCrossing ideal pairing braiding) =
      (5 : K) • ofRaw diagrams (.id ThreeRedTrees.red) := by
  have h := partialPair_redCrossing ideal pairing normalized braiding (Pivotal.plusSign K)
  rw [extracted_parameters] at h
  have val : (((Pivotal.plusSign K).val : K) * (parameters.β : K)⁻¹) = 5 := by rw [beta_inverse]; decide
  rw [val] at h
  exact h

/-- Closing the same crossing with the other pivot gives twelve times
the red identity over the field with seventeen elements. -/
theorem positive_curl_minus :
    PivotalClosure.partialPair ideal pairing (-1 : K) (redCrossing ideal pairing braiding) =
      (12 : K) • ofRaw diagrams (.id ThreeRedTrees.red) := by
  have h := partialPair_redCrossing ideal pairing normalized braiding (Pivotal.minusSign K)
  rw [extracted_parameters] at h
  have val : (((Pivotal.minusSign K).val : K) * (parameters.β : K)⁻¹) = 12 := by rw [beta_inverse]; decide
  rw [val] at h
  exact h

/-- The two closed diagrams are distinguished in the quotient itself. -/
theorem positive_curls_distinct :
    PivotalClosure.partialPair ideal pairing (1 : K) (redCrossing ideal pairing braiding) ≠
      PivotalClosure.partialPair ideal pairing (-1 : K) (redCrossing ideal pairing braiding) := by
  rw [positive_curl_plus, positive_curl_minus]
  intro h
  exact (by decide : (5 : K) ≠ 12)
    (smul_left_injective K (strand_identity_ne_zero ideal pairing (3 : K) normalized none) h)

end TYSemigroups.Examples.F17BraidingCheck
