import TYSemigroups.RedClockMatrices

/-! One-strand recurrence for the prefix-coordinate formulas of Lemma 6B.3. -/

namespace TYSemigroups.Diagram.RedPath

variable {A k : Type*} [CommGroup A] [Field k]

/-- The scalar contributed by a site numbered `l+1`. -/
def actionWeight {r : ℕ} (χ : TYBicharacter A k) (t : A) (a : Fin r → A) (l : ℕ) (x : A) : k :=
  if l % 2 = 0 then χ.value x
    ((RedClock.prefixLabel t a (l/2))⁻¹ * RedClock.prefixLabel t a (l/2+1)) else 1

/-- The new comb path. Only even-numbered paper sites shift a free prefix. -/
def actionTarget {r : ℕ} (a : Fin r → A) (l : ℕ) (x : A) : Fin r → A :=
  if l % 2 = 0 then a else if h : l/2 < r then
    Function.update a ⟨l/2,h⟩ (x⁻¹ * a ⟨l/2,h⟩) else a

private theorem prefix_snoc {r : ℕ} (t : A) (a : Fin r → A) (j : ℕ) (hj : j ≤ r+1) :
    RedClock.prefixLabel 1 (Fin.snoc a t) j = RedClock.prefixLabel t a j := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < r
    · simp only [RedClock.prefixLabel, dif_pos (show j < r+1 by omega), dif_pos h]
      exact Fin.snoc_castSucc (α := fun _ => A) t a ⟨j,h⟩
    · obtain rfl : j = r := by omega
      simp only [RedClock.prefixLabel, dif_pos (Nat.lt_succ_self _), dif_neg (lt_irrefl _)]
      exact Fin.snoc_last _ _

private theorem prefix_interior {r : ℕ} (t : A) (a : Fin r → A) (j : ℕ) (hj : j ≤ r) :
    RedClock.prefixLabel t a j = RedClock.prefixLabel 1 a j := by
  cases j with
  | zero => rfl
  | succ j => simp [RedClock.prefixLabel, show j < r by omega]

theorem actionWeight_snoc (χ : TYBicharacter A k) {r : ℕ} (t : A) (a : Fin r → A)
    (i : Fin (2*r+1)) (x : A) :
    actionWeight χ 1 (Fin.snoc a t) i.val x = actionWeight χ t a i.val x := by
  have hi := i.isLt
  simp only [actionWeight, prefix_snoc t a _ (show i.val / 2 ≤ r+1 by omega),
    prefix_snoc t a _ (show i.val / 2 + 1 ≤ r+1 by omega)]

theorem actionWeight_interior (χ : TYBicharacter A k) {r : ℕ} (t : A) (a : Fin (r+1) → A)
    (i : Fin (2*r+2)) (x : A) :
    actionWeight χ t a i.val x = actionWeight χ 1 a i.val x := by
  have hi := i.isLt
  simp only [actionWeight, prefix_interior t a _ (show i.val / 2 ≤ r+1 by omega),
    prefix_interior t a _ (show i.val / 2 + 1 ≤ r+1 by omega)]

private theorem update_snoc_inside {r : ℕ} (a : Fin r → A) (t x : A) (j : Fin r) :
    Function.update (Fin.snoc (α := fun _ => A) a t) j.castSucc (x⁻¹ * a j) =
      Fin.snoc (Function.update a j (x⁻¹ * a j)) t := by
  funext p
  refine Fin.lastCases ?_ (fun q => ?_) p
  · rw [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last _))]
    simp
  · by_cases h : q = j
    · subst q
      simp
    · simp [Function.update_of_ne h, Function.update_of_ne (show q.castSucc ≠ j.castSucc by simpa)]

theorem actionTarget_snoc {r : ℕ} (t : A) (a : Fin r → A) (i : Fin (2*r+1)) (x : A) :
    actionTarget (Fin.snoc a t) i.val x = Fin.snoc (actionTarget a i.val x) t := by
  have hi := i.isLt
  by_cases h : i.val % 2 = 0
  · simp [actionTarget,h]
  · have hj : i.val / 2 < r := by omega
    simp only [actionTarget,if_neg h,dif_pos hj,dif_pos (show i.val / 2 < r+1 by omega)]
    exact (congrArg (Function.update _ (⟨i.val/2,hj⟩ : Fin r).castSucc)
      (congrArg (x⁻¹ * ·) (Fin.snoc_castSucc (α := fun _ => A) t a ⟨_,hj⟩))).trans
        (update_snoc_inside a t x ⟨_,hj⟩)

theorem actionTarget_last_shift {r : ℕ} (t x : A) (a : Fin r → A) :
    actionTarget (Fin.snoc a t) (2*r+1) x = Fin.snoc a (x⁻¹*t) := by
  simp only [actionTarget, if_neg (show (2*r+1)%2 ≠ 0 by omega), show (2*r+1)/2 = r by omega,
    dif_pos (Nat.lt_succ_self _)]
  change Function.update (Fin.snoc (α := fun _ => A) a t) (Fin.last r) (x⁻¹ * Fin.snoc (α := fun _ => A) a t (Fin.last r)) = _
  rw [Fin.snoc_last]
  funext p
  refine Fin.lastCases ?_ (fun q => ?_) p
  · simp
  · simp [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last _))]

theorem actionWeight_last_clock (χ : TYBicharacter A k) {r : ℕ} (b t x : A) (a : Fin r → A) :
    actionWeight χ t (Fin.snoc a b) (2*r+2) x = χ.value x (b⁻¹*t) := by
  simp only [actionWeight, if_pos (show (2*r+2)%2 = 0 by omega), show (2*r+2)/2 = r+1 by omega,
    RedClock.prefixLabel, dif_pos (Nat.lt_succ_self _), dif_neg (lt_irrefl _)]
  rw [show (⟨r,Nat.lt_succ_self r⟩ : Fin (r+1)) = Fin.last r from rfl, Fin.snoc_last]

end TYSemigroups.Diagram.RedPath
