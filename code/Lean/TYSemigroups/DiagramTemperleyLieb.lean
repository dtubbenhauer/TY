import TYSemigroups.TemperleyLieb
import TYSemigroups.RedTemperleyLieb
import TYSemigroups.RedLocalSnakes

/-! Proposition 7C.1 on `n = d + 2` red strands. -/

namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
include hτ

/-- All defining relations hold for the scaled local-unit projectors in the diagram algebra. -/
theorem temperleyLiebLaws (d : ℕ) : TemperleyLieb.Laws τ⁻¹ (tlGenerator D τ⁻¹ d) where
  quadratic := tlGenerator_sq D τ⁻¹ d
  left i j h := (tlGenerator_adjacent I χ hτ d i j h).1
  right i j h := (tlGenerator_adjacent I χ hτ d i j h).2
  distant i j h := (tlGenerator_distant D τ⁻¹ d i j h).eq

/-- The unital algebra homomorphism from the usual Temperley–Lieb presentation
on `d+2` strands to the presented diagram endomorphisms on that red power. -/
noncomputable def temperleyLiebRepresentation (d : ℕ) : TemperleyLieb.TL τ⁻¹ (d+2) →ₐ[k] B D d :=
  TemperleyLieb.lift (temperleyLiebLaws I χ hτ d)

/-- The generator on the adjacent strands numbered `i.val+1,i.val+2` maps to
`τ⁻¹` times the diagram that projects through the identity of the group ideal. -/
@[simp] theorem temperleyLiebRepresentation_generator (d : ℕ) (i : Fin (d+1)) :
    temperleyLiebRepresentation I χ hτ d (TemperleyLieb.generator τ⁻¹ i) =
      τ⁻¹ • e D d i 1 :=
  TemperleyLieb.lift_generator (temperleyLiebLaws I χ hτ d) i

/-- The unnumbered display after Proposition 7C.1. The image is the placed composite of the normalized cap
and the actual local cup, including when no strands flank the chosen site. -/
theorem temperleyLiebRepresentation_cupCap (d : ℕ) (i : Fin (d+1)) :
    temperleyLiebRepresentation I χ hτ d (TemperleyLieb.generator τ⁻¹ i) =
      place D d i (compQ D (RedDuality.cap I χ I.localUnit rfl)
        (RedDuality.cup I χ I.localUnit rfl)) := by
  rw [temperleyLiebRepresentation_generator]
  unfold RedDuality.cap
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rfl

/-- The channel projector for given strand number and adjacent site. -/
noncomputable def eOnPower {I : GroupIdeal A S} (R : Relations I k)
    (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) (a : A) :
    CategoryTheory.End (Object.mk (R := R) (Word.redPower n (by omega))) :=
  match n, hn, i with
  | d+2, _, i => e R d i a

/-- Proposition 7C.1, with the number of strands as the parameter. -/
noncomputable def powerTemperleyLiebRepresentation (n : ℕ) (hn : 2 ≤ n) :
    TemperleyLieb.TL τ⁻¹ n →ₐ[k] CategoryTheory.End (Object.mk (R := D) (Word.redPower n (by omega))) :=
  match n, hn with
  | d+2, _ => temperleyLiebRepresentation I χ hτ d

@[simp] theorem powerTemperleyLiebRepresentation_generator (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) :
    powerTemperleyLiebRepresentation I χ hτ n hn (TemperleyLieb.generator τ⁻¹ i) =
      τ⁻¹ • eOnPower D n hn i 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n-2, by omega⟩
  exact temperleyLiebRepresentation_generator I χ hτ d i

end TYSemigroups.Diagram.RedSites
