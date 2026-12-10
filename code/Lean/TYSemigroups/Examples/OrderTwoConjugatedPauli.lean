import TYSemigroups.RedDecompositionEntries
import TYSemigroups.Examples.OrderTwoSmallBlocks
import TYSemigroups.ComplexOrderTwo

/-! # The Pauli coupons on the two explicit three-red summands -/
namespace TYSemigroups.Diagram.OrderTwoDecompositions
open CategoryTheory ComplexOrderTwo OrderTwoSmallBlocks SixStrandPauli
noncomputable section

variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    (H : (Fintype.card C₂ : ℂ) * τ^2 = 1)
local notation "D" => globalRelations I bicharacter τ
local notation "J" => Mat_.embedding (Object D)
local notation "E" => threeRedIso data D
local notation "s" => RedSites.u D bicharacter 1
local notation "Idₘ" => ofRaw D (Raw.id (Word.one none))

include H

/-- The two site operators on the numbered copies of the three-red
decomposition. The source is `i` and the target is `j`. -/
theorem threeRedIso_pauli (i j : Fin 2) :
    ((E).conj ((J).map (s 0 g))) i j = Z (![1,g] j) (![1,g] i) • Idₘ ∧
    ((E).conj ((J).map (s 1 g))) i j = X (![1,g] j) (![1,g] i) • Idₘ := by
  let b := threePaths data
  change ((oddSumIso D 1 b).conj _) i j = _ ∧ ((oddSumIso D 1 b).conj _) i j = _
  rw [RedDecomposition.oddConj_entry I bicharacter H, RedDecomposition.oddConj_entry I bicharacter H]
  have hb (l : Fin 2) : b l = fun _ => ![1,g] l := by
    fin_cases l <;> rfl
  rw [hb i, hb j]
  obtain ⟨z,x⟩ := three_sites I H
  rw [← z, ← x]
  constructor <;> rfl

/-- Composition is tested on a nonsymmetric matrix: in the operator product
`s₁s₂` the second site acts first, so the entry from `e` to `g` has sign minus. -/
theorem threeRedIso_clockShift :
    ((E).conj ((J).map (s 0 g * s 1 g))) (0 : Fin 2) (1 : Fin 2) = -Idₘ ∧
    ((E).conj ((J).map (s 0 g * s 1 g))) (1 : Fin 2) (0 : Fin 2) = Idₘ := by
  have comp : (E).conj ((J).map (s 0 g * s 1 g)) =
      (E).conj ((J).map (s 1 g)) ≫ (E).conj ((J).map (s 0 g)) := by
    change (E).conj ((J).map (s 1 g ≫ s 0 g)) = _
    rw [Functor.map_comp, Iso.conj_comp]
  have hid : Idₘ = 𝟙 (Object.mk (R := D) (.one none)) := rfl
  have hg : bicharacter.value g 1 = 1 := by
    rw [bicharacter.value_symm, bicharacter.value_one_left]
  rw [comp]
  constructor <;>
    rw [Mat_.comp_apply] <;>
    erw [Fin.sum_univ_two] <;>
    simp only [(threeRedIso_pauli I H _ _).1, (threeRedIso_pauli I H _ _).2] <;>
    simp [X, Z, Matrix.diagonal_apply, Matrix.cons_val, g_ne_one, Ne.symm g_ne_one,
      TYBicharacter.value_one_left, hg, hid] <;> exact Category.id_comp _

end
end TYSemigroups.Diagram.OrderTwoDecompositions
