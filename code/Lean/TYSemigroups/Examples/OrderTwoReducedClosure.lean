import TYSemigroups.OrderTwoChannels
import TYSemigroups.RedOrderedTrace

/-! Examples 7C.5 and 7G.5 on four red strands. The three-letter
clock word and its square have different closures. -/
namespace TYSemigroups.Diagram.RedSites
open RedPowerTrace
noncomputable section

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
  (J : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
  [h : Fact ((Fintype.card A : k) * τ ^ 2 = 1)] (T : OrderTwoData χ)
local notation "D" => globalRelations J χ τ
local notation "x" => u D χ 2 0 T.g
local notation "y" => u D χ 2 1 T.g
local notation "z" => u D χ 2 2 T.g

/-- The ordered product `s₁s₂s₃` in End(m⁴). -/
def orderTwoTriple : B D 2 := x * y * z

include h in
/-- The six-letter word drawn in Example 7C.5 is the identity coupon. -/
theorem orderTwoTriple_sq : (orderTwoTriple J χ (τ := τ) T) ^ 2 = 1 := by
  have twice (i : Fin 3) : u D χ 2 i T.g * u D χ 2 i T.g = 1 := by
    rw [u_mul, T.g_mul_g, u_one]
  have sandwich (i j : Fin 3) (hij : i.val + 1 = j.val) :
      u D χ 2 i T.g * u D χ 2 j T.g * u D χ 2 i T.g = -u D χ 2 j T.g := by
    have hc : u D χ 2 i T.g * u D χ 2 j T.g = -(u D χ 2 j T.g * u D χ 2 i T.g) := by
      simpa [T.sign] using u_adjacent J χ h.out 2 i j hij T.g T.g
    rw [hc, neg_mul, mul_assoc, twice, mul_one]
  have far : z*x = x*z := (u_disjoint D χ 2 0 2 (by decide) T.g T.g).eq.symm
  calc
    _ = (x*y)*(z*x)*(y*z) := by simp only [orderTwoTriple, sq, mul_assoc]
    _ = (x*y*x)*(z*y*z) := by rw [far]; simp only [mul_assoc]
    _ = -(y*z*y)*z := by rw [sandwich 0 1 rfl]; simp only [neg_mul, mul_assoc]
    _ = 1 := by rw [sandwich 1 2 rfl, neg_neg, twice]

theorem orderTwoTriple_normalized (ρ : Pivotal.Sign k) :
    normalized J χ ρ 4 (by decide) (orderTwoTriple J χ (τ := τ) T) = 0 := by
  classical
  have eq : powerOrderedWord D χ 4 (by decide) (fun _ => T.g) = orderTwoTriple J χ T := by
    simp [powerOrderedWord, orderTwoTriple, List.ofFn_succ, mul_assoc]
  rw [← eq, normalized_powerOrderedWord]
  simp [T.ne_one]

/-- The actual pivotal closure scalar of the three-letter word vanishes. -/
theorem orderTwoTriple_scalar (ρ : Pivotal.Sign k) :
    scalar J χ ρ (Word.redPower 4 (Nat.zero_lt_succ 3)) (orderTwoTriple J χ (τ := τ) T) = 0 := by
  have hz := orderTwoTriple_normalized J χ (τ := τ) T ρ
  rw [normalized_apply, div_eq_zero_iff] at hz
  have ht : τ ≠ 0 := by intro eq; simpa [eq] using h.out
  exact hz.resolve_right (pow_ne_zero _ (mul_ne_zero ρ.val.ne_zero (inv_ne_zero ht)))

/-- The categorical closure of the six-letter coupon is 4 for either pivot. -/
theorem orderTwoTriple_sq_scalar (ρ : Pivotal.Sign k) :
    scalar J χ ρ (Word.redPower 4 (Nat.zero_lt_succ 3)) ((orderTwoTriple J χ (τ := τ) T)^2) = 4 := by
  calc
    _ = (Pivotal.redDimension ρ τ) ^ 4 := by rw [orderTwoTriple_sq, scalar_one_power]
    _ = _ := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Pivotal.redDimension_sq h.out, T.card_eq_two]
      norm_num

end
end TYSemigroups.Diagram.RedSites
