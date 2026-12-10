import TYSemigroups.Examples.ComplexCyclicData
import TYSemigroups.DiagramPivotalClosure
import TYSemigroups.PivotalComplexDimension

/-! The three diagram closures in Example 7F.3. The raw loop has the sign
of τ, while the canonical pivotal loop uses ρ = −1. -/
namespace TYSemigroups.Examples.ComplexCyclic
open Diagram Diagram.ThreeRedTrees Diagram.PivotalClosure
noncomputable section

private theorem inv_negative_tau : (τ₃ (-1))⁻¹ = -(Real.sqrt 3 : ℂ) := by
  simp [τ₃, div_eq_mul_inv]

theorem cubic_negative_pivot :
    (Pivotal.positiveSign (norm₃ (-1) (by norm_num))).val.val = (-1 : ℂ) := by
  change τ₃ (-1) * (Real.sqrt (Fintype.card C₃ : ℝ) : ℂ) = -1
  have h : (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro z
    have := sqrt₃_sq
    rw [z] at this
    norm_num at this
  rw [card₃, Nat.cast_ofNat, τ₃, div_mul_cancel₀ _ h]

variable {S : Type*} [Semigroup S] (J : GroupIdeal C₃ S)
local notation "D" => globalRelations J χ₃ (τ₃ (-1))
local notation "e" => Word.one (some J.localUnit)

theorem cubic_raw_loop :
    compQ D (RedDuality.cup J χ₃ J.localUnit rfl) (RedDuality.cap J χ₃ J.localUnit rfl) =
      (-(Real.sqrt 3 : ℂ)) • ofRaw D (.id e) := by
  rw [RedDuality.loop, inv_negative_tau]

theorem cubic_pivotal_loop :
    closeRed J χ₃ (-1) (ofRaw D (.id red)) =
      (Real.sqrt 3 : ℂ) • ofRaw D (.id e) := by
  rw [closeRed_id, inv_negative_tau, neg_one_mul, neg_neg]

/-- In particular, set the channel label to `g₃` as in the drawing. -/
theorem cubic_partial_channel (a : C₃) :
    partialPair J χ₃ (-1) (binaryProjector D a) =
      (1 / (Real.sqrt 3 : ℂ)) • ofRaw D (.id red) := by
  rw [partialPair_binaryProjector J χ₃ (norm₃ (-1) (by norm_num)) (-1) (by norm_num),
    inv_negative_tau, neg_one_mul, neg_neg, one_div]

end
end TYSemigroups.Examples.ComplexCyclic
