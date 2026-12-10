import TYSemigroups.MixedWords

/-! # Common root counts for Proposition 5E.3

A black boundary contributes at its product, an odd mixed boundary at the red
root, and a positive even boundary at each of the distinct ideal labels.
-/

namespace TYSemigroups.Diagram

variable {A S : Type*} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

open scoped Classical in
/-- The number of copies at an ambient root. `π` is the product of a pure
black boundary and is ignored when there are red strands. -/
noncomputable def mixedRootMultiplicity (p : ℕ) (π t : Option S) : ℕ :=
  if p = 0 then (if π = t then 1 else 0)
  else if p % 2 = 1 then (if t = none then Fintype.card A ^ (p / 2) else 0)
  else if ∃ a : A, some (I.incl a) = t then Fintype.card A ^ (p / 2 - 1) else 0

open scoped Classical in
/-- The five cases of the mixed-word Hom dimension on p. 32.
Only products of boundaries with zero red count enter the formula. -/
noncomputable def mixedHomDimension (p q : ℕ) (πu πv : Option S) : ℕ :=
  if p = 0 then
    if q = 0 then (if πu = πv then 1 else 0)
    else if q % 2 = 0 ∧ ∃ a : A, some (I.incl a) = πu then Fintype.card A ^ (q / 2 - 1) else 0
  else if q = 0 then
    if p % 2 = 0 ∧ ∃ a : A, some (I.incl a) = πv then Fintype.card A ^ (p / 2 - 1) else 0
  else if p % 2 = q % 2 then Fintype.card A ^ ((p + q) / 2 - 1) else 0

variable [Fintype S]

open scoped Classical in
private theorem sum_ideal_weights (c : ℕ) :
    (∑ t : Option S, if ∃ a : A, some (I.incl a) = t then c else 0) = Fintype.card A * c := by
  classical
  let f := fun a : A => some (I.incl a)
  have hf : Function.Injective f := Option.some_injective S |>.comp I.incl_injective
  have h : Finset.univ.filter (fun t : Option S => ∃ a : A, some (I.incl a) = t) =
      Finset.univ.image f := by
    ext t
    simp [f]
  rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_image_of_injective _ hf,
    Finset.card_univ, Nat.nsmul_eq_mul]

open scoped Classical in
omit [Semigroup S] in
private theorem delta_left (t : Option S) (f : Option S → ℕ) :
    (∑ x, (if t = x then 1 else 0) * f x) = f t := by
  simp [ite_mul]

open scoped Classical in
omit [Semigroup S] in
private theorem delta_right (f : Option S → ℕ) (t : Option S) :
    (∑ x, f x * (if t = x then 1 else 0)) = f t := by
  simp [mul_ite]

/-- Summing products of the two root multiplicities gives the closed Hom
dimension. The product of an all-black boundary is always a black label. -/
theorem sum_mixedRootMultiplicity (p q : ℕ) (πu πv : Option S)
    (hu : p = 0 → πu ≠ none) (hv : q = 0 → πv ≠ none) :
    (∑ t : Option S, mixedRootMultiplicity I p πu t * mixedRootMultiplicity I q πv t) =
      mixedHomDimension I p q πu πv := by
  classical
  by_cases hp : p = 0
  · subst p
    change (∑ t, (if πu = t then 1 else 0) * mixedRootMultiplicity I q πv t) = _
    rw [delta_left]
    simp only [mixedRootMultiplicity, mixedHomDimension, if_pos rfl]
    by_cases hq : q = 0
    · simp [hq, eq_comm]
    · by_cases odd : q % 2 = 1
      · have even : q % 2 ≠ 0 := by omega
        simp [hq, odd, even, hu rfl]
      · have even : q % 2 = 0 := by omega
        simp [hq, odd, even]
  by_cases hq : q = 0
  · subst q
    change (∑ t, mixedRootMultiplicity I p πu t * (if πv = t then 1 else 0)) = _
    rw [delta_right]
    simp only [mixedRootMultiplicity, mixedHomDimension, if_pos rfl, if_neg hp]
    by_cases odd : p % 2 = 1
    · have even : p % 2 ≠ 0 := by omega
      simp [odd, even, hv rfl]
    · have even : p % 2 = 0 := by omega
      simp [odd, even]
  simp only [mixedRootMultiplicity, mixedHomDimension, if_neg hp, if_neg hq]
  by_cases op : p % 2 = 1 <;> by_cases oq : q % 2 = 1
  · have exponent : p / 2 + q / 2 = (p + q) / 2 - 1 := by omega
    simp [op, oq, ite_mul, mul_ite, ← pow_add, exponent]
  · have even : q % 2 = 0 := by omega
    simp [op, oq, even, ite_mul]
  · have even : p % 2 = 0 := by omega
    simp [op, oq, even, mul_ite]
  · have ep : p % 2 = 0 := by omega
    have eq : q % 2 = 0 := by omega
    have exp : (p + q) / 2 - 1 = (p / 2 - 1 + (q / 2 - 1)) + 1 := by omega
    simp only [if_neg op, if_neg oq, if_pos (ep.trans eq.symm)]
    have combine (t : Option S) :
        (if ∃ a : A, some (I.incl a) = t then Fintype.card A ^ (p / 2 - 1) else 0) *
        (if ∃ a : A, some (I.incl a) = t then Fintype.card A ^ (q / 2 - 1) else 0) =
        (if ∃ a : A, some (I.incl a) = t then
          Fintype.card A ^ (p / 2 - 1) * Fintype.card A ^ (q / 2 - 1) else 0) := by
      by_cases ht : ∃ a : A, some (I.incl a) = t <;> simp [ht]
    simp_rw [combine]
    rw [sum_ideal_weights, ← pow_add, exp, pow_succ, Nat.mul_comm]

end TYSemigroups.Diagram
