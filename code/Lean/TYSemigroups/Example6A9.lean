import TYSemigroups.ThreeRedEvaluation

/-!
# The first diagram in Example 6A.9

The lower left channel is `1`, the middle right channel is `g`, and the
upper left channel is `g`. Thus (6A.5) reads row `g` and column `1`.
With χ(g,g) = ζ = 3 in the field of thirteen elements, the printed coefficient
ζ/3 is 1. Interchanging the outer channels gives ζ⁻¹/3 = 3. The conjunction
`cyclic_sign_check` records the printed orientation first and the opposite one second.
-/

namespace TYSemigroups.Diagram.Example6A9

open ThreeRedTrees ThreeRedSign

variable {S : Type*} [Semigroup S] (I : GroupIdeal C₃ S)

local notation "D" => globalRelations I bicharacter (3 : K)

/-- The scalar for the opposite orientation, from `g` to `1`. -/
theorem oriented_scalar :
    bicharacter.value ((1 : C₃) * g⁻¹) g / (Fintype.card C₃ : K) = 3 := by
  simpa only [one_mul, inv_one, mul_one, TYBicharacter.value_inv_left] using
    offDiagonal_scalars.2.1

/-- The opposite orientation has `L_g` at the bottom and `L₁` at the top. -/
theorem drawn_sandwich :
    compQ D (leftProjector I bicharacter (τ := 3) g)
      (compQ D (rightProjector I bicharacter g) (leftProjector I bicharacter 1)) =
        (3 : K) • matrixUnit I bicharacter 1 g := by
  rw [triple_projector I bicharacter normalization, oriented_scalar]

/-- The transposed diagram has an entry different from the printed diagram's coefficient. -/
theorem drawn_sandwich_ne_printed :
    compQ D (leftProjector I bicharacter (τ := 3) g)
      (compQ D (rightProjector I bicharacter g) (leftProjector I bicharacter 1)) ≠
        matrixUnit I bicharacter 1 g := by
  rw [drawn_sandwich]
  intro h
  have he := congrArg (fun f => evaluateMatrix I bicharacter normalization f 1 g) h
  simp only [map_smul, evaluate_matrixUnit, Matrix.smul_apply, Matrix.stdBasisMatrix,
    and_self, if_true, smul_eq_mul, mul_one] at he
  exact offDiagonal_scalars.2.2 he.symm

/-- The pure group example uses the whole of C₃ as its group ideal. -/
def cyclicIdeal : GroupIdeal C₃ C₃ where
  incl := MulHom.id _
  incl_injective := fun _ _ h => h
  left_closed s a := ⟨s * a, rfl⟩
  right_closed a s := ⟨a * s, rfl⟩

/-- Both orientations as concrete endomorphisms for S = A = C₃. -/
theorem cyclic_sign_check :
    let R := globalRelations cyclicIdeal bicharacter (3 : K)
    let L := leftProjector cyclicIdeal bicharacter (τ := 3)
    let P := rightProjector cyclicIdeal bicharacter (τ := 3)
    let E := matrixUnit cyclicIdeal bicharacter (τ := 3)
    compQ R (L 1) (compQ R (P g) (L g)) = E g 1 ∧
    compQ R (L g) (compQ R (P g) (L 1)) = (3 : K) • E 1 g ∧
    compQ R (L g) (compQ R (P g) (L 1)) ≠ E 1 g :=
  ⟨offDiagonal_diagram cyclicIdeal, drawn_sandwich cyclicIdeal, drawn_sandwich_ne_printed cyclicIdeal⟩

end TYSemigroups.Diagram.Example6A9
