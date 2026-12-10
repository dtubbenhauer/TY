import TYSemigroups.Examples.BraidingOutsideIdeal
import TYSemigroups.SimpleAssociatorEntries

/-! # The three mixed associator entries in Example 5A.3

The black input at the boundary is always `s = (g,1)`. The internal channels
`e = (1,0)` and `a = (g,0)` are objects of the proper ideal.
-/
namespace TYSemigroups.Examples.BraidingOutsideIdeal
open ComplexOrderTwo Diagram
open VertexGauge.RawCoefficients
noncomputable section

local notation "H₀" => normalization sqrtTwo_sq
local notation "Φ" => simpleAssociator ideal bicharacter H₀
local notation "s₀" => some outside
local notation "e₀" => some (ideal.incl 1)
local notation "a₀" => some (ideal.incl g)

def smsLeft : LeftChannel ideal s₀ none s₀ none :=
  ⟨⟨none, by simp [outputs, FusionRules.simple]⟩, by simp [outputs, FusionRules.simple]⟩

def smsRight : RightChannel ideal s₀ none s₀ none :=
  ⟨⟨none, by simp [outputs, FusionRules.simple]⟩, by simp [outputs, FusionRules.simple]⟩

def smmLeft (a : C₂) : LeftChannel ideal s₀ none none (some (ideal.incl a)) :=
  ⟨⟨none, by simp [outputs, FusionRules.simple]⟩, by simp [outputs, FusionRules.simple]⟩

def smmRight (a b : C₂) (h : outside * ideal.incl b = ideal.incl a) :
    RightChannel ideal s₀ none none (some (ideal.incl a)) :=
  ⟨⟨some (ideal.incl b), by simp [outputs, FusionRules.simple]⟩, by simp [outputs, FusionRules.simple, h]⟩

/-- The coefficient of α_(s,m,s) on its unique red channel is −1. -/
theorem outside_sms_entry :
    Φ s₀ none s₀ none (Finsupp.single smsLeft 1) smsRight = -1 := by
  rw [simpleAssociator_entry]
  simp [smsLeft, smsRight, ChannelKernels.forward, entry, normalized, scalar,
    admissible, localLabel, outside_retracts]
  exact value_g_g

/-- At total output e, the right intermediate label is a and the coefficient is 1. -/
theorem outside_smm_e_entry :
    Φ s₀ none none e₀ (Finsupp.single (smmLeft 1) 1) (smmRight 1 g (by decide)) = 1 := by
  rw [simpleAssociator_entry]
  simp [smmLeft, smmRight, ChannelKernels.forward, entry, normalized, scalar,
    admissible, localLabel, outside_retracts, ideal.retraction_incl]

/-- At total output a, the right intermediate label is e and the coefficient is 1. -/
theorem outside_smm_a_entry :
    Φ s₀ none none a₀ (Finsupp.single (smmLeft g) 1) (smmRight g 1 (by decide)) = 1 := by
  rw [simpleAssociator_entry]
  simp [smmLeft, smmRight, ChannelKernels.forward, entry, normalized, scalar,
    admissible, localLabel, outside_retracts, ideal.retraction_incl]

end
end TYSemigroups.Examples.BraidingOutsideIdeal
