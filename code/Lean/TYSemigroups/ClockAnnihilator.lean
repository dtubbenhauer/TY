import TYSemigroups.LocalFourier
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

/-! The annihilator of a proper subgroup for the bicharacter of a normalized
TY datum. Fourier inversion detects the indicator of the subgroup even in
positive characteristic. In exponent two a nonzero isotropic annihilator
gives an explicit isometry preserving the accessible labels. -/

namespace TYSemigroups.TYBicharacter

variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)

/-- Characters in the subgroup annihilator distinguish any specified
outside label from the subgroup, over the given TY field. -/
theorem exists_annihilator_separating [Fintype A] (hN : (Fintype.card A : k) ≠ 0)
    (K : Subgroup A) {a : A} (ha : a ∉ K) :
    ∃ v : A, (∀ x ∈ K, χ.value v x = 1) ∧ χ.value v a ≠ 1 := by
  classical
  by_contra absent
  let f : A → k := fun v => ∑ x : K, χ.value v x
  have zero_off (v : A) (hn : ¬ ∀ x ∈ K, χ.value v x = 1) : f v = 0 := by
    push_neg at hn
    obtain ⟨z, hz, hvz⟩ := hn
    let z' : K := ⟨z,hz⟩
    apply eq_zero_of_mul_eq_self_left hvz
    have h := (Group.mulLeft_bijective z').sum_comp (fun x : K => χ.value v x)
    simpa only [f, Subgroup.coe_mul, χ.value_mul_right, Finset.mul_sum, z'] using h
  have recover (t : A) :
      (∑ x : K, if (x : A) = t then (Fintype.card A : k) else 0) =
        ∑ v : A, f v * χ.value t⁻¹ v := by
    calc
      _ = ∑ x : K, ∑ v : A, χ.value ((x : A) * t⁻¹) v := by simp_rw [χ.orthogonality]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        simp only [f, Finset.sum_mul, χ.value_mul_left]
        exact Finset.sum_congr rfl fun x _ => by rw [χ.value_symm (x : A) v]
  have same : (∑ v : A, f v * χ.value a⁻¹ v) = ∑ v : A, f v * χ.value (1 : A)⁻¹ v := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ∀ x ∈ K, χ.value v x = 1
    · have hv' : χ.value v a = 1 := by_contra fun hh => absent ⟨v,hv,hh⟩
      rw [χ.value_inv_left, χ.value_symm a v, hv', inv_one, inv_one, χ.value_one_left]
    · rw [zero_off v hv, zero_mul, zero_mul]
  rw [← recover, ← recover] at same
  have no_eq (x : K) : (x : A) ≠ a := fun e => ha (e ▸ x.property)
  have coe_one (x : K) : (x : A) = 1 ↔ x = 1 :=
    ⟨fun e => Subtype.ext e, fun e => by simp [e]⟩
  simp only [if_neg (no_eq _), Finset.sum_const_zero, coe_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at same
  exact hN same.symm

/-- The double annihilator recovers the subgroup, under the perfect
TY pairing. Both inclusions are stated at a given label. -/
theorem mem_iff_annihilators_trivial [Fintype A] (hN : (Fintype.card A : k) ≠ 0)
    (K : Subgroup A) (a : A) :
    a ∈ K ↔ ∀ v : A, (∀ x ∈ K, χ.value v x = 1) → χ.value v a = 1 := by
  constructor
  · exact fun ha v hv => hv a ha
  · intro hall
    by_contra ha
    obtain ⟨v,hv,hne⟩ := exists_annihilator_separating χ hN K ha
    exact hne (hall v hv)

/-- A proper subgroup of a normalized TY group has a nonidentity annihilator. -/
theorem exists_nontrivial_annihilator [Fintype A] {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1) (K : Subgroup A) (hK : K ≠ ⊤) :
    ∃ v : A, v ≠ 1 ∧ ∀ x ∈ K, χ.value v x = 1 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K := by
    by_contra! h
    exact hK (top_unique fun x _ => h x)
  have hn : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at H
  obtain ⟨v,hvK,hva⟩ := exists_annihilator_separating χ hn K ha
  exact ⟨v,fun h => hva (h ▸ χ.value_one_left a), hvK⟩

private theorem sign_of_ne_one (ha : ∀ a : A, a*a=1) {x v : A}
    (hx : χ.value x v ≠ 1) : χ.value x v = -1 := by
  apply (mul_self_eq_one_iff.mp _).resolve_left hx
  rw [← χ.value_mul_left, ha, χ.value_one_left]

open scoped Classical in
private noncomputable def transvectionMap (v x : A) : A :=
  if χ.value x v = 1 then x else x * v

private theorem transvection_mul (ha : ∀ a : A, a*a=1) (v x y : A) :
    transvectionMap χ v (x*y) = transvectionMap χ v x * transvectionMap χ v y := by
  classical
  by_cases hx : χ.value x v = 1 <;> by_cases hy : χ.value y v = 1
  · simp [transvectionMap, χ.value_mul_left, hx, hy]
  · simp [transvectionMap, χ.value_mul_left, hx, hy, mul_assoc]
  · simp [transvectionMap, χ.value_mul_left, hx, hy, mul_assoc, mul_left_comm, mul_comm]
  · have hp : χ.value x v * χ.value y v = 1 := by
      rw [sign_of_ne_one χ ha hx, sign_of_ne_one χ ha hy]; simp
    simp [transvectionMap, χ.value_mul_left, hp, hx, hy, mul_mul_mul_comm x v y v, ha v]

private theorem transvection_inv (ha : ∀ a : A, a*a=1) {v : A} (hv : χ.value v v = 1) :
    Function.Involutive (transvectionMap χ v) := by
  classical
  intro x
  by_cases hx : χ.value x v = 1 <;> simp [transvectionMap, hx, χ.value_mul_left, hv, mul_assoc, ha]

private theorem transvection_form (ha : ∀ a : A, a*a=1) {v : A} (hv : χ.value v v = 1)
    (x y : A) : χ.value (transvectionMap χ v x) (transvectionMap χ v y) = χ.value x y := by
  classical
  have hy' : χ.value v y = χ.value y v := χ.value_symm v y
  by_cases hx : χ.value x v = 1 <;> by_cases hy : χ.value y v = 1
  · simp [transvectionMap, hx, hy]
  · simp [transvectionMap, hx, hy, χ.value_mul_right]
  · simp [transvectionMap, hx, hy, χ.value_mul_left, hy']
  · simp only [transvectionMap, if_neg hx, if_neg hy]
    rw [χ.value_mul_left, χ.value_mul_right, χ.value_mul_right, hv, hy',
      sign_of_ne_one χ ha hx, sign_of_ne_one χ ha hy]
    ring

/-- An isometry moving a specified outside label while fixing the subgroup pointwise. The
characteristic label belongs to the subgroup, making every annihilator
isotropic. The equivalence sends x to x*v on the nontrivial character fibre. -/
theorem exists_isometry_moving [Fintype A] {τ : k} (H : (Fintype.card A : k) * τ ^ 2 = 1)
    (ha : ∀ a : A, a*a=1) (K : Subgroup A) (d : A)
    (hd : ∀ x : A, χ.value d x = χ.value x x) (hdK : d ∈ K) {y : A} (hy : y ∉ K) :
    ∃ T : A ≃* A, (∀ x y, χ.value (T x) (T y) = χ.value x y) ∧
      (∀ x ∈ K, T x = x) ∧ T y ≠ y := by
  classical
  have hn : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at H
  obtain ⟨v, hvK, hvy⟩ := exists_annihilator_separating χ hn K hy
  have hv : v ≠ 1 := fun h => hvy (h ▸ χ.value_one_left y)
  have hvv : χ.value v v = 1 := by rw [← hd, χ.value_symm d v, hvK d hdK]
  let T : A ≃* A :=
    { toFun := transvectionMap χ v, invFun := transvectionMap χ v
      left_inv := transvection_inv χ ha hvv, right_inv := transvection_inv χ ha hvv
      map_mul' := transvection_mul χ ha v }
  refine ⟨T, transvection_form χ ha hvv, ?_, ?_⟩
  · intro x hx
    change transvectionMap χ v x = x
    simp [transvectionMap, χ.value_symm x v, hvK x hx]
  · have hne : χ.value y v ≠ 1 := (χ.value_symm y v).trans_ne hvy
    change transvectionMap χ v y ≠ y
    simpa [transvectionMap, hne] using hv

/-- A proper subgroup containing the characteristic label has a nonidentity
pointwise stabilizer in the isometry group. -/
theorem exists_isometry_fixing [Fintype A] {τ : k} (H : (Fintype.card A : k) * τ ^ 2 = 1)
    (ha : ∀ a : A, a*a=1) (K : Subgroup A) (hK : K ≠ ⊤) (d : A)
    (hd : ∀ x : A, χ.value d x = χ.value x x) (hdK : d ∈ K) :
    ∃ T : A ≃* A, (∀ x y, χ.value (T x) (T y) = χ.value x y) ∧
      (∀ x ∈ K, T x = x) ∧ ∃ x, T x ≠ x := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra! h
    exact hK (top_unique fun x _ => h x)
  obtain ⟨T,hT,hfix,hmove⟩ := exists_isometry_moving χ H ha K d hd hdK hy
  exact ⟨T, hT, hfix, y, hmove⟩

end TYSemigroups.TYBicharacter
