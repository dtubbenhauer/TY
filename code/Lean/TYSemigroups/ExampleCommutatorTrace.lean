import TYSemigroups.RedCommutator
import TYSemigroups.RedPowerClosure
import TYSemigroups.CyclicPivotalTraceClient

/-! The commutator word of three-strand diagrams over the field of thirteen
elements. We first commute the two actual Fourier units using (6C.3);
pivotal closure then takes the trace of that scalar identity. -/
namespace TYSemigroups.Diagram.Example6A9
open RedPowerTrace RedSites ThreeRedSign
local notation "J" => GroupIdeal.whole C₃
local notation "R" => globalRelations J bicharacter (3 : K)
local notation "ρ" => Pivotal.minusSign K
local instance commutatorNormalization : Fact ((Fintype.card C₃ : K) * (3 : K)^2 = 1) := ⟨normalization⟩

/-- T₃(s t s⁻¹ t⁻¹)=9. -/
theorem normalized_commutator_nine :
    normalized J bicharacter (τ := (3 : K)) ρ 3 (by decide) threeCommutator = 9 := by
  rw [threeCommutator_eq, map_smul, normalized_one, smul_eq_mul, mul_one]

/-- The unnormalized local pivotal closure reads 4 on the unit strand. -/
theorem pivotal_commutator_four :
    scalar J bicharacter (τ := (3 : K)) ρ (Word.redPower 3 (by decide)) threeCommutator = 4 := by
  rw [threeCommutator_eq, map_smul, scalar_one_power]
  change (9 : K) * ((-1 : K) * (3 : K)⁻¹)^3 = 4
  rw [inv_eq_of_mul_eq_one_right (by decide : (3 : K)*9=1)]
  decide

open CategoryTheory in
/-- The same unnormalized value as an equality in the ambient diagram Hom-space. -/
theorem commutator_closure :
    ambientClosure J bicharacter (τ := (3 : K)) ρ 3 (by decide) threeCommutator =
      (4 : K) • 𝟙 (IdealRelabelling.closureBoundary J bicharacter (τ := (3 : K))) := by
  rw [ambientClosure_eq_scalar, pivotal_commutator_four]

end TYSemigroups.Diagram.Example6A9
