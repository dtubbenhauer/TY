import TYSemigroups.Examples.ComplexCyclicData
import TYSemigroups.FourStrandPairProjectors
import TYSemigroups.RedDisjoint
import TYSemigroups.WholeGroupIdeal

/-! # The complex four-strand root polynomial, Example 6E.3

For `V = u₁(g)u₃(g)` the three root blocks have eigenvalues
`1, ζ, ζ²`. The polynomial in `V` is the central projection in the
actual four-red algebra, where its products give the pair-tree units.
-/

namespace TYSemigroups.Examples.ComplexCyclic
open Diagram Diagram.RedSites Diagram.RedBlocks Diagram.FourStrandBlock
open scoped Classical
noncomputable section

variable (ν : ℂ) (hν : ν ^ 2 = 1)
local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J χ₃ (τ₃ ν)

/-- Product of the first and third placed clocks, in `End(m⁴)`. -/
def fourStrandV : B D 2 := u D χ₃ 2 0 g₃ * u D χ₃ 2 2 g₃

private theorem prefix_four (x : C₃) :
    prefixProduct D χ₃ 1 x 2 le_rfl = u D χ₃ 2 0 x * u D χ₃ 2 2 x := by
  simp [prefixProduct]

/-- On the root labelled `g^j`, the product acts by `ζ^j` on every column. -/
theorem fourStrandV_block (j : ℕ) :
    evenEquiv J χ₃ (τ₃ ν) (norm₃ ν hν) 1 (fourStrandV ν) (g₃ ^ j) =
      Matrix.diagonal (fun _ => ζ ^ j) := by
  rw [fourStrandV, ← prefix_four, evenEquiv_prefixProduct]
  have hχ : χ₃.value g₃ (g₃ ^ j) = ζ ^ j := by simpa using χ₃_powers 1 j
  ext x y
  by_cases h : x = y <;> simp [RedClock.clock, RedClock.prefixLabel, hχ, Matrix.diagonal_apply, h]

private theorem sum_three {M : Type*} [AddCommMonoid M] (f : C₃ → M) :
    ∑ x, f x = f 1 + f g₃ + f (g₃ ^ 2) := by
  exact Fin.sum_univ_three (fun x : Fin 3 => f (Multiplicative.ofAdd (show ZMod 3 from x)))

private theorem fourStrandV_sq :
    u D χ₃ 2 0 (g₃ ^ 2) * u D χ₃ 2 2 (g₃ ^ 2) = (fourStrandV ν)^2 := by
  rw [fourStrandV, (u_disjoint D χ₃ 2 0 2 (by decide) g₃ g₃).mul_pow]
  simp only [pow_two, u_mul]

/-- The root-`g` central projection, written as the printed polynomial. -/
theorem fourStrand_rootPolynomial :
    rootProjector D χ₃ 1 g₃ =
      (1 / 3 : ℂ) • (1 + (ζ ^ 2) • fourStrandV ν + ζ • (fourStrandV ν)^2) := by
  rw [rootProjector, sum_three, card₃]
  have hχ : χ₃.value (g₃ ^ 2) g₃ = ζ ^ 2 := by simpa using χ₃_powers 2 1
  have hχinv : (ζ ^ 2)⁻¹ = ζ := by rw [← ζ_inv, inv_inv]
  rw [prefix_four ν 1, prefix_four ν g₃, prefix_four ν (g₃ ^ 2), fourStrandV_sq ν,
    χ₃.value_one_left, χ₃_generator, hχ, inv_one, one_smul, u_one, u_one, one_mul,
    ζ_inv, hχinv]
  norm_num [one_div, fourStrandV]

include hν in
/-- Multiplication by the polynomial isolates any specified pair-tree matrix
unit in the three-dimensional root-`g` block. -/
theorem fourStrand_polynomial_pairUnit (a d : C₃) :
    (3 : ℂ) • (((1 / 3 : ℂ) •
      (1 + (ζ ^ 2) • fourStrandV ν + ζ • (fourStrandV ν)^2)) *
        e D 2 0 a * e D 2 1 1 * e D 2 0 d) = pairUnit J χ₃ g₃ a d := by
  rw [← fourStrand_rootPolynomial]
  simpa only [card₃, Nat.cast_ofNat] using pairUnit_from_projectors J χ₃ (norm₃ ν hν) g₃ a d

end
end TYSemigroups.Examples.ComplexCyclic
