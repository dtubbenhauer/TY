import TYSemigroups.SixStrandPauli
import TYSemigroups.FourStrandPairExample
import Mathlib.Data.Matrix.Notation

/-! # The small Pauli blocks of Example 6E.4
The actual Fourier coupons act on the unique free prefix (the first red
pair). The last Fourier coupon also detects the fixed four-strand root. -/
namespace TYSemigroups.Diagram.OrderTwoSmallBlocks
open ComplexOrderTwo RedClock RedBlocks RedSites SixStrandPauli
noncomputable section

variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    (H : (Fintype.card C₂ : ℂ) * τ^2 = 1)
local notation "D" => globalRelations I bicharacter τ
local notation "s" => u D bicharacter
private abbrev channel (x : C₂) : Path C₂ 1 := fun _ => x

private theorem value_g_one : bicharacter.value g 1 = 1 := by
  rw [bicharacter.value_symm, bicharacter.value_one_left]

/-- Matrices in the left splitting-comb basis indexed by the first pair. -/
def threeSite (i : Fin 2) : Matrix C₂ C₂ ℂ :=
  (oddEquiv I bicharacter τ H 1 (s 1 i g)).submatrix channel channel

/-- Four strands with fixed root t and the same free prefix. -/
def fourSite (i : Fin 3) (t : C₂) : Matrix C₂ C₂ ℂ :=
  (evenEquiv I bicharacter τ H 1 (s 2 i g) t).submatrix channel channel

private theorem channel_eq (x y : C₂) : channel x = channel y ↔ x = y :=
  ⟨fun h => congrFun h 0, fun h => congrArg channel h⟩

private theorem update_channel (x y : C₂) : Function.update (channel x) 0 y = channel y := by
  funext i
  rw [Subsingleton.elim i 0, Function.update_self]

private theorem inv_label (x : C₂) : x⁻¹ = x := by
  rcases cases_eq x with rfl | rfl <;> decide

theorem three_sites : threeSite I H 0 = Z ∧ threeSite I H 1 = X := by
  classical
  constructor <;> ext x y <;>
    simp only [threeSite, oddEquiv_u I bicharacter H 0, Matrix.submatrix_apply, oddOp, operator] <;>
    norm_num <;>
    simp [clock, shift, prefixLabel, Matrix.diagonal_apply, Z, X, inv_label, update_channel, channel_eq]

theorem four_sites (t : C₂) :
    fourSite I H 0 t = Z ∧ fourSite I H 1 t = X ∧
      fourSite I H 2 t = bicharacter.value g t • Z := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> ext x y <;>
    simp only [fourSite, evenEquiv_u I bicharacter H 1, Matrix.submatrix_apply, evenOp, operator,
      show (2 : Fin 3).val = 2 by rfl] <;>
    norm_num <;>
    simp [clock, shift, prefixLabel, Matrix.diagonal_apply, Z, X, inv_label, update_channel, channel_eq,
      TYBicharacter.value_mul_right, mul_comm]

/-- At the group and nonidentity roots the last Pauli matrices have opposite signs. -/
theorem last_at_roots : fourSite I H 2 1 = Z ∧ fourSite I H 2 g = -Z := by
  constructor <;> simp [(four_sites I H _).2.2, value_g_one]

omit [Fintype S] in
/-- The central root projections as polynomials in the first and last coupons. -/
theorem central_projections :
    rootProjector D bicharacter 1 1 = (2 : ℂ)⁻¹ • (1 + s 2 0 g * s 2 2 g) ∧
    rootProjector D bicharacter 1 g = (2 : ℂ)⁻¹ • (1 - s 2 0 g * s 2 2 g) := by
  let T : OrderTwoData bicharacter := ⟨g, g_ne_one, cases_eq, value_g_g⟩
  have card : Fintype.card C₂ = 2 := rfl
  constructor <;> rw [rootProjector, T.sum_eq_pair] <;>
    simp [T, card, prefixProduct, value_g_one, TYBicharacter.value_one_left, sub_eq_add_neg]

/-- Read the matrix of the three-projector word (6E.5) with both axes in
the printed channel order (1,g). -/
def projectorWordBlock (t : C₂) : Matrix (Fin 2) (Fin 2) ℂ :=
  let coord := fun i : Fin 2 => channel (![1,g] i)
  (evenEquiv I bicharacter τ H 1 (e D 2 0 1 * e D 2 1 g * e D 2 2 1) t).submatrix coord coord

theorem projector_word_blocks :
    projectorWordBlock I H 1 = (2 : ℂ)⁻¹ • !![1,0;0,0] ∧
    projectorWordBlock I H g = -(2 : ℂ)⁻¹ • !![0,1;0,0] := by
  let T : OrderTwoData bicharacter := ⟨g, g_ne_one, cases_eq, value_g_g⟩
  have hw := FourStrandBlock.orderTwo_projector_word I bicharacter H T
  dsimp only [T] at hw
  letI : DecidableEq C₂ := Classical.decEq _
  let E := evenEquiv I bicharacter τ H 1
  have block : E (e D 2 0 1 * e D 2 1 g * e D 2 2 1) =
      (2 : ℂ)⁻¹ • (Pi.single (1 : C₂) (Matrix.stdBasisMatrix (channel 1) (channel 1) (1 : ℂ)) : Blocks ℂ C₂ C₂ 1) -
      (2 : ℂ)⁻¹ • (Pi.single g (Matrix.stdBasisMatrix (channel 1) (channel g) (1 : ℂ)) : Blocks ℂ C₂ C₂ 1) := by
    rw [hw]
    apply (E.toLinearMap.map_sub _ _).trans
    apply (congrArg₂ (· - ·) (E.toLinearMap.map_smul _ _) (E.toLinearMap.map_smul _ _)).trans
    change (2 : ℂ)⁻¹ • E (FourStrandBlock.pairUnit I bicharacter 1 1 1) -
      (2 : ℂ)⁻¹ • E (FourStrandBlock.pairUnit I bicharacter g 1 g) = _
    rw [show E (FourStrandBlock.pairUnit I bicharacter 1 1 1) = _ from
      FourStrandBlock.evenEquiv_pairUnit I bicharacter H 1 1 1,
      show E (FourStrandBlock.pairUnit I bicharacter g 1 g) = _ from
      FourStrandBlock.evenEquiv_pairUnit I bicharacter H g 1 g]
  unfold E at block
  constructor <;> ext i j <;>
    simp only [projectorWordBlock, Matrix.submatrix_apply, block, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne g_ne_one, Pi.single_eq_of_ne (Ne.symm g_ne_one),
      smul_zero, sub_zero, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.stdBasisMatrix, Matrix.of_apply, channel_eq] <;>
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val, channel_eq, g_ne_one, Ne.symm g_ne_one]


include H in
/-- The dimensions of the actual endomorphism spaces for three, four and five strands. -/
theorem dimensions :
    Module.finrank ℂ (B D 1) = 4 ∧ Module.finrank ℂ (B D 2) = 8 ∧
      Module.finrank ℂ (B D 3) = 16 := by
  exact ⟨finrank_end_redPower I bicharacter τ H 3 (by decide),
    finrank_end_redPower I bicharacter τ H 4 (by decide),
    finrank_end_redPower I bicharacter τ H 5 (by decide)⟩

end
end TYSemigroups.Diagram.OrderTwoSmallBlocks
