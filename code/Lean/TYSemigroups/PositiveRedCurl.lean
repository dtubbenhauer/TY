import TYSemigroups.RedCrossingSquare
import TYSemigroups.DiagramPivotalClosure
import TYSemigroups.PivotalProjectorTrace

/-! The positive curl, Lemma 8D.4. Close the second leg of the positive
component of the given braiding, using the local cup and pivotal cap. -/

namespace TYSemigroups.Diagram.Braiding
open ThreeRedTrees PivotalClosure

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ

/-- Linearity of closure in the coupon between the two bends. -/
noncomputable def partialPairLinear (ρ : k) : RedSites.B D 0 →ₗ[k] Hom D red red where
  toFun := partialPair I χ ρ
  map_add' x y := by simp only [partialPair, map_add, LinearMap.add_apply]
  map_smul' x y := by
    simp only [partialPair, map_smul, LinearMap.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The scalar sum for a positive curl uses the reciprocal Gauss sum. -/
theorem positiveCurl_sum (p : χ.BraidingParameters τ) (ha : ∀ a : A, a*a=1)
    (H : (Fintype.card A : k) * τ^2=1) (ρ : Pivotal.Sign k) :
    (∑ a : A, (p.β : k) / (p.q a : k) * ((ρ.val : k) * τ⁻¹)⁻¹) =
      (ρ.val : k) * (p.β : k)⁻¹ := by
  have hG : (p.β : k)⁻¹ ^ 2 = τ * ∑ a, (p.q a : k)⁻¹ := by
    simpa only [reciprocalParameters, TYBicharacter.Refinement.gauss, Units.val_inv_eq_inv_val]
      using (reciprocalParameters χ p ha H).beta_sq
  have hρ : (ρ.val : k)⁻¹ = (ρ.val : k) :=
    inv_eq_of_mul_eq_one_right (by simpa only [← sq] using Pivotal.val_sq ρ)
  simp only [← Finset.sum_mul, div_eq_mul_inv, ← Finset.mul_sum, mul_inv_rev, inv_inv, hρ]
  calc
    _ = (ρ.val : k) * ((p.β : k) * (τ * ∑ a, (p.q a : k)⁻¹)) := by ring
    _ = _ := by rw [← hG, inv_pow]; field_simp; ring

variable [Fintype S] (H : (Fintype.card A : k) * τ^2 = 1)

/-- The actual red crossing closed on the right in the ambient quotient.
Both end vertices of the closure use the ideal identity, including for
an ambient semigroup with no identity. -/
theorem partialPair_redCrossing (c : (additiveSemigroupal D).Braiding) (ρ : Pivotal.Sign k) :
    partialPair I χ (ρ.val : k) (redCrossing I χ c) =
      ((ρ.val : k) * ((parametersOfDiagram I χ H c).β : k)⁻¹) • ofRaw D (.id red) := by
  let L := partialPairLinear I χ (τ := τ) (ρ.val : k)
  change L (redCrossing I χ c) = _
  rw [redCrossing_eq_sum I χ H, map_sum]
  simp only [map_smul]
  have he (a : A) : L (RedSites.binary D a) = ((ρ.val : k) * τ⁻¹)⁻¹ • ofRaw D (.id red) :=
    partialPair_binaryProjector I χ H _ (Pivotal.val_sq ρ) a
  simp only [he, smul_smul, ← Finset.sum_smul]
  rw [positiveCurl_sum χ _ (exponent_two_of_braiding I χ H c) H ρ]

end TYSemigroups.Diagram.Braiding
