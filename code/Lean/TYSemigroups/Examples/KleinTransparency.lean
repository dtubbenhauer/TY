import TYSemigroups.Examples.KleinRibbonData
import TYSemigroups.HopfLinks

/-! The transparency conclusions of Examples 8G.2 and 8G.3, tested against
all finite sums of local diagrams. -/
open CategoryTheory
namespace TYSemigroups.Examples.KleinRibbon
open ComplexOrderTwo Diagram Diagram.Braiding Diagram.ErasedWord
noncomputable section
local instance : Fact ((Fintype.card A : ℂ)*τ^2=1) := ⟨normalized⟩

abbrev transparent (d : Choice) (a : Option A) : Prop :=
  ∀ Y, Hopf.monodromy J (form d) (braiding d) (simpleSum J (form d) (τ := τ) a) Y = 𝟙 _

theorem transparent_black (d : Choice) (a : A) :
    transparent d (some a) ↔ (match d with
    | .alternating | .signedAlternating => True
    | .diagonal => a = 1 ∨ a = xy) := by
  rw [transparent, Hopf.black_transparent_iff, value_formula]
  cases d <;> rcases label_cases a with rfl|rfl|rfl|rfl <;>
    norm_num [x,y,xy,g_ne_one,Ne.symm g_ne_one, Prod.ext_iff,bichar_right_one]

theorem transparent_red (d : Choice) :
    transparent d none ↔ d = .alternating := by
  rw [transparent, Hopf.red_transparent_iff, extracted]
  cases d with
  | alternating => simp [form,symplectic_self,parameters,beta]
  | signedAlternating =>
    change ((∀ a : A, symplectic.value a a = 1) ∧ Complex.I^2 = 1) ↔ _
    norm_num
    intro h
    cases h
  | diagonal =>
    change ((∀ a : A, (form .diagonal).value a a = 1) ∧ phase^2 = 1) ↔ _
    constructor
    · intro h
      have := h.1 x
      norm_num [value_formula,x,bichar_right_one] at this
    · intro h
      cases h

end
end TYSemigroups.Examples.KleinRibbon
