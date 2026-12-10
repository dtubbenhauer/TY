import TYSemigroups.FourStrandPairProjectors
import TYSemigroups.OrderTwoChannels
import TYSemigroups.RedTreeUnitClosure

/-! # The order-two diagram (6E.5) and its closure (§7F) -/
open CategoryTheory
namespace TYSemigroups.Diagram.FourStrandBlock
open RedPath RedBlocks RedSites RedPowerTrace
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1) (T : OrderTwoData χ)
local notation "D" => globalRelations I χ τ
local notation "E" => evenEquiv I χ τ H 1

include H in
/-- Example 6E.4, equation (6E.5), as the signed sum of two literal pairwise trees. -/
theorem orderTwo_projector_word :
    e D 2 0 1 * e D 2 1 T.g * e D 2 2 1 =
      (2 : k)⁻¹ • pairUnit I χ 1 1 1 - (2 : k)⁻¹ • pairUnit I χ T.g 1 T.g := by
  classical
  have hsum : rootProjector D χ 1 1 + rootProjector D χ 1 T.g = 1 := by
    apply (E).injective
    rw [map_add, evenEquiv_rootProjector, evenEquiv_rootProjector, map_one]
    funext t
    rcases T.cases t with rfl | rfl <;> simp [Pi.single_eq_of_ne, T.ne_one, Ne.symm T.ne_one]
  have inv : T.g⁻¹ = T.g := inv_eq_of_mul_eq_one_right T.g_mul_g
  calc
    _ = (rootProjector D χ 1 1 + rootProjector D χ 1 T.g) *
        e D 2 0 1 * e D 2 1 T.g * e D 2 2 1 := by rw [hsum, one_mul]
    _ = _ := by
      simp only [add_mul, sandwich_pair_trees I χ H, one_mul, inv_one, mul_one, inv,
        χ.value_one_left, T.sign, T.card_eq_two, Nat.cast_ofNat, one_div, neg_div, neg_smul,
        sub_eq_add_neg]

variable [hτ : Fact ((Fintype.card A : k)*τ^2 = 1)]
include hτ in
/-- The pivotal closure scalar of (6E.5) is one half for either pivot. -/
theorem orderTwo_projector_word_trace (ρ : Pivotal.Sign k) :
    scalar I χ ρ (evenWord 1) (e D 2 0 1 * e D 2 1 T.g * e D 2 2 1) = (2 : k)⁻¹ := by
  classical
  rw [orderTwo_projector_word I χ hτ.out T, map_sub, map_smul, map_smul]
  have tr (t y x : A) : scalar I χ ρ (τ := τ) (evenWord 1) (pairUnit I χ t y x) = if y = x then 1 else 0 := by
    rw [pairUnit_eq_fixedPair I χ hτ.out]
    change scalar I χ ρ _ (RedCells.matrixUnit I χ τ _ (some (I.incl t))
      (evenIndexEquiv D 1 t (fun _ => y)) (evenIndexEquiv D 1 t (fun _ => x))) = _
    rw [scalar_matrixUnit]
    have he : (fun _ : Fin 1 => y) = (fun _ => x) ↔ y = x := ⟨fun e => congrFun e 0, fun e => funext (fun _ => e)⟩
    simp [he]
  simp [tr, Ne.symm T.ne_one]

end
end TYSemigroups.Diagram.FourStrandBlock
