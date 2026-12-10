import TYSemigroups.TYCyclicOrbits
import Mathlib.Data.Fintype.Units

/-! # The cyclic exponent orbits for orders two, three and five -/
namespace TYSemigroups.TYBicharacter.Cyclic

def tagThree (u : (ZMod 3)ˣ) : Bool := decide ((u : ZMod 3) = 1)
def tagFive (u : (ZMod 5)ˣ) : Bool := decide ((u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4)

theorem squares_two (u v : (ZMod 2)ˣ) : ∃ w : (ZMod 2)ˣ, v*w^2=u := by
  revert u v
  decide

theorem squares_three (u v : (ZMod 3)ˣ) : (∃ w : (ZMod 3)ˣ, v*w^2=u) ↔ tagThree u=tagThree v := by
  revert u v
  decide

theorem squares_five (u v : (ZMod 5)ˣ) : (∃ w : (ZMod 5)ˣ, v*w^2=u) ↔ tagFive u=tagFive v := by
  revert u v
  decide

theorem tagThree_surjective : Function.Surjective tagThree := by
  change ∀ b : Bool, ∃ u : (ZMod 3)ˣ, tagThree u = b
  decide

theorem tagFive_surjective : Function.Surjective tagFive := by
  change ∀ b : Bool, ∃ u : (ZMod 5)ˣ, tagFive u = b
  decide

end TYSemigroups.TYBicharacter.Cyclic
