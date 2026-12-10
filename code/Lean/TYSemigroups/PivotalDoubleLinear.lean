import TYSemigroups.PivotalDoubleFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

open CategoryTheory MonoidalCategory

namespace TYSemigroups.Pivotal
variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [MonoidalPreadditive C]

theorem mate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]

instance doubleDualAdditive : (doubleDual C).Additive where
  map_add := fun {X Y f g} => by change ((f + g)ᘁ)ᘁ = (fᘁ)ᘁ + (gᘁ)ᘁ; rw [mate_add, mate_add]

variable (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C]

theorem mate_smul {X Y : C} (z : k) (f : X ⟶ Y) : (z • f)ᘁ = z • fᘁ := by simp [rightAdjointMate]

instance doubleDualLinear : (doubleDual C).Linear k where
  map_smul f r := by change ((r • f)ᘁ)ᘁ = r • (fᘁ)ᘁ; rw [mate_smul, mate_smul]

end TYSemigroups.Pivotal
