import TYSemigroups.OrderTwoIdeal
import TYSemigroups.OrderTwoChannels
import Mathlib.Tactic.Abel

/-! The change of generators in Proposition 7C.4, in an arbitrary algebra over the
ground field. The proof uses the anticommutator identity before specializing
the two operators to a pair of adjacent sites. -/
namespace TYSemigroups.TemperleyLieb
variable {A k B : Type*} [CommGroup A] [Field k] [Ring B] [Algebra k B] {d : ℕ}

/-- The anticommutator of the shifted generators is twice the additional adjacent relation. -/
theorem clock_anticommutator (δ : k) (hδ : δ ^ 2 = 2) (a b : B) :
    (δ • a - 1) * (δ • b - 1) + (δ • b - 1) * (δ • a - 1) =
      (2 : k) • adjacentExpression δ a b := by
  simp only [adjacentExpression, mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm,
    ← sq, hδ, smul_add, two_smul]
  abel

/-- With nonzero loop parameter, the anticommutator recovers the extra adjacent relation. -/
theorem adjacentExpression_eq_zero_of_anticommute (δ : k) (hδ : δ ^ 2 = 2)
    (hδ0 : δ ≠ 0) (a b : B)
    (h : (δ • a - 1) * (δ • b - 1) = -((δ • b - 1) * (δ • a - 1))) :
    adjacentExpression δ a b = 0 := by
  have htwo : (2 : k) ≠ 0 := hδ ▸ pow_ne_zero 2 hδ0
  have hz := clock_anticommutator δ hδ a b
  rw [h, neg_add_cancel] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left htwo

private theorem clock_square (δ : k) (hδ : δ ^ 2 = 2) (a : B) (ha : a * a = δ • a) :
    (δ • a - 1) * (δ • a - 1) = 1 := by
  have hh : δ * δ = 2 := by simpa [pow_two] using hδ
  simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm, hh, ha, two_smul]
  abel

private theorem clock_distant (δ : k) (a b : B) (hab : a * b = b * a) :
    (δ • a - 1) * (δ • b - 1) = (δ • b - 1) * (δ • a - 1) := by
  simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm, hab]
  abel

/-- Extend the shifted generator to a copy of the order-two group at a site. -/
noncomputable def clockLetter (δ : k) (U : Fin d → B) (i : Fin d) (x : A) : B := by
  classical
  exact if x = 1 then 1 else δ • U i - 1

@[simp] theorem clockLetter_one (δ : k) (U : Fin d → B) (i : Fin d) :
    clockLetter δ U i (1 : A) = 1 := by simp [clockLetter]

@[simp] theorem clockLetter_of_ne_one (δ : k) (U : Fin d → B) (i : Fin d)
    {x : A} (hx : x ≠ 1) : clockLetter δ U i x = δ • U i - 1 := by simp [clockLetter, hx]

/-- The extra adjacent relation implies anticommutation after the change of generators. -/
theorem clock_anticommute_of_adjacentExpression (δ : k) (hδ : δ ^ 2 = 2)
    (a b : B) (hab : adjacentExpression δ a b = 0) :
    (δ • a - 1) * (δ • b - 1) = -((δ • b - 1) * (δ • a - 1)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [clock_anticommutator δ hδ, hab, smul_zero]

/-- The order-two clock presentation is satisfied in any algebra whose
Temperley–Lieb generators satisfy the extra adjacent relation of Proposition 7C.4. -/
theorem orderTwoClockLaws {χ : TYBicharacter A k} (H : OrderTwoData χ)
    {δ : k} (hδ : δ ^ 2 = 2) {U : Fin d → B} (hU : Laws δ U)
    (hrel : ∀ i j : Fin d, i.val + 1 = j.val → adjacentExpression δ (U i) (U j) = 0) :
    ClockPresentation.Laws χ (clockLetter δ U) := by
  have right_one (x : A) : χ.value x 1 = 1 := (χ.value_symm x 1).trans (χ.value_one_left x)
  constructor
  · exact clockLetter_one δ U
  · intro i x y
    rcases H.cases x with rfl | rfl <;> rcases H.cases y with rfl | rfl <;>
      simp [H.ne_one, H.g_mul_g, clock_square δ hδ (U i) (hU.quadratic i)]
  · intro i j hij x y
    rcases H.cases x with rfl | rfl <;> rcases H.cases y with rfl | rfl <;>
      simp [H.ne_one, H.sign, right_one,
        clock_anticommute_of_adjacentExpression δ hδ (U i) (U j) (hrel i j hij)]
  · intro i j hij x y
    rcases H.cases x with rfl | rfl <;> rcases H.cases y with rfl | rfl <;>
      simp [H.ne_one, clock_distant δ (U i) (U j) (hU.distant i j hij)]

end TYSemigroups.TemperleyLieb
