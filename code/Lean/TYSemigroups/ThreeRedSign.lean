import TYSemigroups.ThreeRed
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # The off-diagonal three-red coefficient over the field of thirteen elements -/

namespace TYSemigroups.ThreeRedSign

abbrev C₃ := Multiplicative (ZMod 3)
abbrev K := ZMod 13

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The label `g` corresponds to exponent 1 in the additive notation of C₃. -/
def g : C₃ := Multiplicative.ofAdd 1

private def zeta : Kˣ := ⟨3, 9, by decide, by decide⟩

private def entry (a b : C₃) : Kˣ := zeta ^ (a.toAdd.val * b.toAdd.val)

private def char (a : C₃) : C₃ →* Kˣ where
  toFun := entry a
  map_one' := by
    apply Units.ext
    exact (by decide : ∀ a : C₃, (entry a 1 : K) = 1) a
  map_mul' b c := by
    apply Units.ext
    exact (by decide : ∀ a b c : C₃, (entry a (b * c) : K) =
      (entry a b : K) * (entry a c : K)) a b c

/-- The symmetric nondegenerate pairing `(i,j) ↦ 3^(ij)`. -/
def bicharacter : TYBicharacter C₃ K where
  pairing :=
    { toFun := char
      map_one' := by
        apply MonoidHom.ext
        intro b
        apply Units.ext
        exact (by decide : ∀ b : C₃, (entry 1 b : K) = 1) b
      map_mul' := by
        intro a b
        apply MonoidHom.ext
        intro c
        apply Units.ext
        exact (by decide : ∀ a b c : C₃, (entry (a*b) c : K) =
          (entry a c : K) * (entry b c : K)) a b c }
  symmetric := by
    intro a b
    apply Units.ext
    change (entry a b : K) = (entry b a : K)
    rw [entry, entry, Nat.mul_comm]
  nondegenerate := by
    intro a ha
    refine ⟨g, ?_⟩
    change entry a g ≠ 1
    exact (by decide : ∀ a : C₃, a ≠ 1 → entry a g ≠ 1) a ha

theorem normalization : (Fintype.card C₃ : K) * (3 : K)^2 = 1 := by decide

/-- Source exponent 0, target exponent 1, middle exponent 1.
The prescribed scalar is 3/3 = 1; the inverse-character convention gives 9/3 = 3. -/
theorem offDiagonal_scalars :
    bicharacter.value (g * (1 : C₃)⁻¹) g / (Fintype.card C₃ : K) = 1 ∧
    (bicharacter.value (g * (1 : C₃)⁻¹) g)⁻¹ / (Fintype.card C₃ : K) = 3 ∧
    (1 : K) ≠ 3 := by
  have hv : bicharacter.value (g * (1 : C₃)⁻¹) g = 3 := by decide
  have hc : Fintype.card C₃ = 3 := by decide
  have hn : (3 : K) ≠ 0 := by decide
  have hi : (3 : K)⁻¹ = 9 := (inv_eq_of_mul_eq_one_right (by decide : (3 : K) * 9 = 1))
  rw [hv, hc]
  norm_cast
  exact ⟨div_self hn, (div_eq_iff hn).2 (by rw [hi]; decide), by decide⟩

theorem offDiagonal_entry : ThreeRed.rightProjector bicharacter 3 g g 1 = 1 := by
  rw [ThreeRed.rightProjector_apply bicharacter normalization]
  exact offDiagonal_scalars.1

end TYSemigroups.ThreeRedSign
