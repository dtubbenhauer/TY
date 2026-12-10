import TYSemigroups.RedClockMatrices

/-! Generating each matrix unit in the path coordinates of Theorem 6C.1.
The products of consecutive difference clocks are prefix clocks. Fourier
inversion isolates a prefix value. Intersecting those projections fixes the
entire source path and block. An even-site shift changes one free prefix. -/

namespace TYSemigroups.RedClock

noncomputable section
open scoped Classical

variable {A k J : Type*} [CommGroup A] [Fintype A] [Field k] {r : ℕ}
variable (χ : TYBicharacter A k)

private def diagonalTest (p : J → Path A r → Prop) : Blocks k J A r :=
  fun t => Matrix.diagonal (fun a => if p t a then 1 else 0)

omit [CommGroup A] in
private theorem diagonalTest_and (p q : J → Path A r → Prop) :
    diagonalTest (k := k) (fun t a => p t a ∧ q t a) = diagonalTest p * diagonalTest q := by
  funext t
  simp only [diagonalTest, Pi.mul_apply]
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext a
  by_cases h : p t a <;> simp [h]

omit [CommGroup A] [Fintype A] in
private theorem diagonalTest_true :
    diagonalTest (k := k) (fun (_ : J) (_ : Path A r) => True) = 1 := by
  funext t
  simp [diagonalTest, Matrix.diagonal_one]

/-- Fourier inversion of all characters of one path label gives its level-set projector. -/
theorem clock_projection {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
    (f : J → Path A r → A) (b : A) :
    τ^2 • (∑ x : A, (χ.value x b)⁻¹ • clock χ f x) =
      (fun t => Matrix.diagonal (fun a => if f t a = b then 1 else 0) : Blocks k J A r) := by
  classical
  ext t row col
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    clock, smul_eq_mul, Matrix.diagonal_apply]
  by_cases eq : row = col
  · subst col
    simp only [if_true]
    have orth := χ.orthogonality (f t row) b
    have scalar (x : A) :
        (χ.value x b)⁻¹ * χ.value x (f t row) = χ.value (f t row * b⁻¹) x := by
      rw [χ.value_mul_left, χ.value_inv_left, χ.value_symm x b, χ.value_symm x (f t row), mul_comm]
    simp_rw [scalar]
    rw [orth]
    split_ifs <;> simp_all [mul_comm]
  · simp [eq]

omit [Fintype A] in
theorem prefixClock_zero (t₀ : J → A) (x : A) :
    clock (r := r) χ (fun t a => prefixLabel (t₀ t) a 0) x = 1 := by
  classical
  funext t
  simp [clock, prefixLabel, χ.value_symm x 1, Matrix.diagonal_one]

theorem prefixClock_succ (t₀ : J → A) (j : ℕ) (x : A) :
    clock (r := r) χ (fun t a => prefixLabel (t₀ t) a (j+1)) x =
      clock χ (fun t a => prefixLabel (t₀ t) a j) x *
      clock χ (fun t a => (prefixLabel (t₀ t) a j)⁻¹ * prefixLabel (t₀ t) a (j+1)) x := by
  classical
  funext t
  simp only [clock, Pi.mul_apply]
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext a
  rw [← χ.value_mul_right]
  simp

private def blockUnit (t : J) (b a : Path A r) : Blocks k J A r :=
  fun s => if s = t then Matrix.stdBasisMatrix b a 1 else 0

omit [CommGroup A] in
private theorem diagonalPath_mem (B : Subalgebra k (Blocks k J A r))
    (t : J) (a : Path A r)
    (ht : diagonalTest (fun s _ => s = t) ∈ B)
    (ha : ∀ i : Fin r, diagonalTest (fun (_ : J) p => p i = a i) ∈ B) :
    blockUnit t a a ∈ B := by
  classical
  have sel (F : Finset (Fin r)) :
      diagonalTest (fun s p => s = t ∧ ∀ i ∈ F, p i = a i) ∈ B := by
    induction F using Finset.induction_on with
    | empty => simpa using ht
    | @insert j F hj ih =>
      convert B.mul_mem (ha j) ih using 1
      rw [← diagonalTest_and]
      apply congrArg (diagonalTest (k := k))
      funext s p
      apply propext
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
  convert sel Finset.univ using 1
  ext s i j
  by_cases hs : s = t
  · subst s
    by_cases hij : i = j
    · subst i
      have iff : (∀ i ∈ (Finset.univ : Finset (Fin r)), j i = a i) ↔ j = a := by
        simp [funext_iff]
      simp [diagonalTest, blockUnit, iff, Matrix.stdBasisMatrix, eq_comm, funext_iff]
    · have h : ¬ (a = i ∧ a = j) := fun p => hij (p.1.symm.trans p.2)
      simp [blockUnit, diagonalTest, Matrix.diagonal_apply, Matrix.stdBasisMatrix, hij,h]
  · simp [blockUnit, diagonalTest, Matrix.diagonal_apply, hs]

private theorem shift_blockUnit (i : Fin r) (x : A) (t : J) (b a : Path A r) :
    shift (k := k) i x * blockUnit t b a =
        blockUnit t (Function.update b i (x⁻¹ * b i)) a := by
  classical
  ext s row col
  by_cases hs : s = t
  · simp only [Pi.mul_apply, blockUnit, if_pos hs]
    by_cases hc : col = a
    · subst col
      rw [Matrix.StdBasisMatrix.mul_right_apply_same]
      simp [shift, Matrix.stdBasisMatrix, eq_comm]
    · rw [Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ hc]
      simp [Matrix.stdBasisMatrix, Ne.symm hc]
  · simp [blockUnit, hs]

private theorem allUnits_mem (B : Subalgebra k (Blocks k J A r))
    (hd : ∀ t a, blockUnit t a a ∈ B)
    (hshift : ∀ i x, shift i x ∈ B) (t : J) (b a : Path A r) : blockUnit t b a ∈ B := by
  classical
  let patch (F : Finset (Fin r)) (j : Fin r) := if j ∈ F then b j else a j
  have step (F : Finset (Fin r)) : blockUnit t (patch F) a ∈ B := by
    induction F using Finset.induction_on with
    | empty => simpa [patch] using hd t a
    | @insert j F hj ih =>
      let x := patch F j * (b j)⁻¹
      have he := B.mul_mem (hshift j x) ih
      rw [shift_blockUnit] at he
      convert he using 2
      funext i
      by_cases h : i = j
      · subst i
        simp [patch,x,hj, mul_assoc]
      · simp [patch, h, Function.update_of_ne h]
  simpa [patch] using step Finset.univ

omit [CommGroup A] in
private theorem eq_top_of_units [Fintype J] (B : Subalgebra k (Blocks k J A r))
    (h : ∀ t b a, blockUnit t b a ∈ B) : B = ⊤ := by
  classical
  apply top_unique
  intro M _
  have entry (s t : J) (b a i j : Path A r) (v : k) :
      (v • blockUnit t b a) s i j = if s = t then (if b = i then (if a = j then v else 0) else 0) else 0 := by
    by_cases ht : s = t <;> by_cases hb : b = i <;> by_cases ha : a = j <;>
      simp [blockUnit, ht,hb,ha,Matrix.stdBasisMatrix]
  have decomp : M = ∑ t : J, ∑ b : Path A r, ∑ a : Path A r, M t b a • blockUnit t b a := by
    ext t i j
    simp only [Finset.sum_apply, Matrix.sum_apply, entry]
    simp
  rw [decomp]
  exact B.sum_mem fun t _ => B.sum_mem fun b _ => B.sum_mem fun a _ => B.smul_mem (h t b a) _

variable {n : ℕ} (endpoint : J → A)

/-- The subalgebra containing the operators for all sites in a segment. -/
def siteAlgebra (n r : ℕ) : Subalgebra k (Blocks k J A r) :=
  Algebra.adjoin k (Set.range (fun ix : Fin n × A => operator (r := r) χ endpoint ix.1 ix.2))

private theorem operator_mem (i : Fin n) (x : A) :
    operator χ endpoint i x ∈ siteAlgebra χ endpoint n r :=
  Algebra.subset_adjoin ⟨(i,x),rfl⟩

/-- Multiplying the clocks through position 2j-1 measures the label after 2j leaves. -/
theorem prefixClock_mem {j : ℕ} (hj : 2*j ≤ n+1) (x : A) :
    clock χ (fun t a => prefixLabel (endpoint t) a j) x ∈ siteAlgebra χ endpoint n r := by
  induction j with
  | zero =>
    rw [prefixClock_zero]
    exact (siteAlgebra χ endpoint n r).one_mem
  | succ j ih =>
    have hjn : 2*j < n := by omega
    have h := operator_mem (r := r) χ endpoint ⟨2*j,hjn⟩ x
    simp [operator] at h
    rw [prefixClock_succ]
    exact (siteAlgebra χ endpoint n r).mul_mem (ih (by omega)) h

private theorem selection_mem {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
    {j : ℕ} (hj : 2*j ≤ n+1) (b : A) :
    diagonalTest (fun t a => prefixLabel (endpoint t) a j = b) ∈ siteAlgebra χ endpoint n r := by
  rw [show diagonalTest (k := k) (r := r) (fun t a => prefixLabel (endpoint t) a j = b) = _ from
    (clock_projection (r := r) χ hτ (fun t a => prefixLabel (endpoint t) a j) b).symm]
  apply (siteAlgebra χ endpoint n r).smul_mem
  exact (siteAlgebra χ endpoint n r).sum_mem fun x _ =>
    (siteAlgebra χ endpoint n r).smul_mem (prefixClock_mem χ endpoint hj x) _

private theorem partial_generation [Fintype J] {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1) (hn : 2*r ≤ n)
    (hroot : ∀ t : J, diagonalTest (fun s (_ : Path A r) => s = t) ∈ siteAlgebra χ endpoint n r) :
    siteAlgebra χ endpoint n r = ⊤ := by
  apply eq_top_of_units
  apply allUnits_mem
  · intro t a
    apply diagonalPath_mem _ t a (hroot t)
    intro i
    have Hi := selection_mem (r := r) (n := n) χ endpoint hτ (j := i.val+1) (by omega) (a i)
    simpa only [prefixLabel, dif_pos i.isLt] using Hi
  · intro i x
    have hj : 2*i.val+1 < n := by omega
    have H := operator_mem (r := r) χ endpoint ⟨2*i.val+1,hj⟩ x
    have hdiv : (2*i.val+1)/2 = i.val := by omega
    have hmod : (2*i.val+1)%2 ≠ 0 := by omega
    simpa only [operator, if_neg hmod, hdiv, dif_pos i.isLt] using H

/-- In an even red power the last clock also distinguishes the endpoint block. -/
theorem evenOp_generates {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1) (r : ℕ) :
    Algebra.adjoin k (Set.range (fun ix : Fin (2*r+1) × A => evenOp χ r ix.1 ix.2)) = ⊤ := by
  apply partial_generation χ id hτ (by omega)
  intro t
  simpa only [prefixLabel, dif_neg (Nat.lt_irrefl r), id_eq] using
    (selection_mem (r := r) (n := 2*r+1) χ id hτ (j := r+1) (by omega) t)

/-- For an odd red power the clocks and shifts generate the single full matrix block. -/
theorem oddOp_generates {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1) (r : ℕ) :
    Algebra.adjoin k (Set.range (fun ix : Fin (2*r) × A => oddOp χ r ix.1 ix.2)) = ⊤ := by
  let t₀ := fun _ : PUnit.{1} => (1 : A)
  have gen : siteAlgebra χ t₀ (2*r) r = ⊤ := by
    apply partial_generation χ t₀ hτ le_rfl
    intro t
    have h : (fun (s : PUnit.{1}) (_ : Path A r) => s = t) = (fun _ _ => True) := by
      funext s _
      simp
    rw [h, diagonalTest_true]
    exact (siteAlgebra χ t₀ (2*r) r).one_mem
  let C := Algebra.adjoin k (Set.range (fun ix : Fin (2*r) × A => oddOp χ r ix.1 ix.2))
  let eval : Blocks k PUnit.{1} A r →ₐ[k] Matrix (Path A r) (Path A r) k := Pi.evalAlgHom _ _ PUnit.unit
  have le : siteAlgebra χ t₀ (2*r) r ≤ C.comap eval := by
    apply Algebra.adjoin_le
    rintro _ ⟨ix,rfl⟩
    exact Algebra.subset_adjoin (show oddOp χ r ix.1 ix.2 ∈ _ from ⟨ix,rfl⟩)
  rw [gen] at le
  apply top_unique
  intro M _
  exact le (show (fun _ => M) ∈ (⊤ : Subalgebra k (Blocks k PUnit.{1} A r)) from trivial)


/-- The coefficient of the projection to pair-channel `b` in Lemma 6B.3.
The column is the source path and the row is the target path. The equality
with an update means precisely that every other free prefix is unchanged. -/
noncomputable def projectorEntry {d r : ℕ} (t : A) (i : Fin d) (b : A)
    (row col : Path A r) : k :=
  if i.val % 2 = 0 then
    if row = col ∧ (prefixLabel t col (i.val/2))⁻¹ * prefixLabel t col (i.val/2+1) = b
      then 1 else 0
  else if hj : i.val/2 < r then
    let j : Fin r := ⟨i.val/2,hj⟩
    if row = Function.update col j (row j)
      then χ.value (row j * (col j)⁻¹) b / (Fintype.card A : k) else 0
  else 0

/-- Inverting a shift has support on one-coordinate replacements. This is
the second projector formula of Lemma 6B.3, with `row` the target path. -/
theorem shift_projection_entry (j : Fin r) (b : A) (row col : Path A r) (s : J) :
    (Fintype.card A : k)⁻¹ * (∑ x : A, (χ.value x b)⁻¹ * shift j x s row col) =
      if row = Function.update col j (row j)
        then χ.value (row j * (col j)⁻¹) b / (Fintype.card A : k) else 0 := by
  classical
  have eq (x : A) : row = Function.update col j (x⁻¹ * col j) ↔
      row = Function.update col j (row j) ∧ x = col j * (row j)⁻¹ := by
    constructor
    · intro h
      have hj : row j = x⁻¹ * col j := by simpa using congrFun h j
      exact ⟨by simpa only [hj] using h, by simp [hj]⟩
    · rintro ⟨h,rfl⟩
      simpa [mul_assoc] using h
  by_cases h : row = Function.update col j (row j)
  · have e₁ (x : A) : shift (k := k) j x s row col =
          if x = col j * (row j)⁻¹ then 1 else 0 := by
      unfold shift
      by_cases hx : x = col j * (row j)⁻¹
      · rw [if_pos ((eq x).mpr ⟨h,hx⟩), if_pos hx]
      · rw [if_neg (fun hh => hx ((eq x).mp hh).2), if_neg hx]
    rw [if_pos h]
    simp only [e₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← χ.value_inv_left, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  · have e₀ (x : A) : shift (k := k) j x s row col = 0 :=
      if_neg fun hx => h ((eq x).mp hx).1
    simp only [e₀, mul_zero, Finset.sum_const_zero, if_neg h]

/-- Fourier inversion of a site operator gives the two explicit projector
coefficients, including the off-diagonal character quotient on shift sites. -/
theorem operator_projection_entry {n : ℕ} {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
    (t₀ : J → A) (s : J) (i : Fin n) (b : A) (row col : Path A r) :
    (Fintype.card A : k)⁻¹ * (∑ x : A, (χ.value x b)⁻¹ * operator χ t₀ i x s row col) =
      projectorEntry χ (t₀ s) i b row col := by
  classical
  by_cases hi : i.val % 2 = 0
  · let f (t : J) (a : Path A r) :=
      (prefixLabel (t₀ t) a (i.val/2))⁻¹ * prefixLabel (t₀ t) a (i.val/2+1)
    have hc := congrArg (fun M : Blocks k J A r => M s row col) (clock_projection χ hτ f b)
    have ht : τ^2 = (Fintype.card A : k)⁻¹ := eq_inv_of_mul_eq_one_right hτ
    simp only [Pi.smul_apply, Matrix.smul_apply, Finset.sum_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.diagonal_apply, ht] at hc
    simp only [operator, if_pos hi]
    change (Fintype.card A : k)⁻¹ * (∑ x : A, (χ.value x b)⁻¹ * clock χ f x s row col) = _
    rw [hc]
    by_cases hrc : row = col
    · subst row
      simp [projectorEntry, hi, f]
    · simp [projectorEntry, hi, hrc]
  · by_cases hj : i.val/2 < r
    · simpa [operator, projectorEntry, hi, hj] using shift_projection_entry χ (⟨i.val/2,hj⟩ : Fin r) b row col s
    · simp [operator, projectorEntry, hi, hj]

end
end TYSemigroups.RedClock
