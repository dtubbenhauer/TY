import TYSemigroups.BlackStrandAction
import TYSemigroups.ThreeRedSign

/-! A sign-sensitive test of right absorption on the actual two-red
endomorphism over the field of thirteen elements. -/
namespace TYSemigroups.Diagram.BlackStrand
open ThreeRedSign RedSites

variable {S : Type*} [Semigroup S] (I : GroupIdeal C₃ S)
local notation "D" => globalRelations I bicharacter (3 : K)

/-- In the C₃ example χ(g,g) = 3. Right absorption scales the nonzero
Fourier clock by 9, and scaling by 3 gives a different morphism. -/
theorem cyclic_transport_sign :
    transport I bicharacter (3 : K) (I.incl g) (u D bicharacter 0 0 g) =
        (9 : K) • u D bicharacter 0 0 g ∧
    transport I bicharacter (3 : K) (I.incl g) (u D bicharacter 0 0 g) ≠
        (3 : K) • u D bicharacter 0 0 g := by
  have hi : (bicharacter.value g g)⁻¹ = (9 : K) := by
    rw [show bicharacter.value g g = (3 : K) by decide]
    exact inv_eq_of_mul_eq_one_right (by decide)
  rw [transport_u, I.retraction_incl, hi]
  refine ⟨rfl, ?_⟩
  exact (smul_left_injective K (binary_clock_ne_zero I bicharacter normalization g)).ne (by decide)

end TYSemigroups.Diagram.BlackStrand
