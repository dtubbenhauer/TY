import TYSemigroups.DiagramPivotalClosure
import TYSemigroups.Example6A9

/-! The two loop normalizations, and the second-strand partial trace, in the
existing cyclic order-three example over the field of thirteen elements. -/
namespace TYSemigroups.Diagram.Example6A9

open ThreeRedTrees ThreeRedSign PivotalClosure

variable {S : Type*} [Semigroup S] (I : GroupIdeal C₃ S)
local notation "D" => globalRelations I bicharacter (3 : K)
local notation "e" => Word.one (some I.localUnit)

private theorem inv_three : (3 : K)⁻¹ = 9 :=
  inv_eq_of_mul_eq_one_right (by decide : (3 : K) * 9 = 1)

/-- The unflagged cup and cap close to 9 at the ideal identity. -/
theorem rawLoop_nine :
    compQ D (RedDuality.cup I bicharacter I.localUnit rfl)
      (RedDuality.cap I bicharacter I.localUnit rfl) = (9 : K) • ofRaw D (.id e) := by
  rw [RedDuality.loop, inv_three]

/-- Placing ρ = −1 on the red closure gives 4 at that same black boundary. -/
theorem redDimension_four :
    closeRed I bicharacter (-1) (ofRaw D (.id red)) = (4 : K) • ofRaw D (.id e) := by
  rw [closeRed_id, inv_three, neg_one_mul]
  rfl

/-- Closing the second leg of any of the three channel projectors yields
10 times the identity diagram on the remaining red strand. -/
theorem partialProjector_ten (a : C₃) :
    partialPair I bicharacter (-1) (binaryProjector D a) = (10 : K) • ofRaw D (.id red) := by
  rw [partialPair_binaryProjector I bicharacter normalization (-1) (by simp), inv_three]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by decide : ((-1 : K) * 9) * 10 = 1)

end TYSemigroups.Diagram.Example6A9
