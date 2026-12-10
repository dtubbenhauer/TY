import TYSemigroups.Diagram
import Mathlib.Data.Option.NAry

/-! The statistics of a nonempty boundary used in Proposition 5E.3.
The black product is defined on pure black boundaries in a semigroup. -/

namespace TYSemigroups.Diagram.Word

variable {S : Type*}

/-- Number of occurrences of the red label. -/
def redCount (W : Word S) : ℕ := (W.head :: W.tail).countP Option.isNone

@[simp] theorem redCount_one (x : Option S) :
    (one x).redCount = if x.isNone then 1 else 0 := by
  cases x <;> simp [redCount, one]

@[simp] theorem redCount_append (U V : Word S) :
    (U.append V).redCount = U.redCount + V.redCount := by
  change List.countP _ ((U.head :: U.tail) ++ V.head :: V.tail) = _
  exact List.countP_append

/-- Positive tensor power of the red strand. -/
def redPower (n : ℕ) (_ : 0 < n) : Word S := ⟨none, List.replicate (n - 1) none⟩

@[simp] theorem redCount_redPower (n : ℕ) (hn : 0 < n) :
    (redPower n hn : Word S).redCount = n := by
  cases n with
  | zero => omega
  | succ d =>
    change (none :: List.replicate d (none : Option S)).countP Option.isNone = d + 1
    clear hn
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ, List.countP_cons_of_pos (by rfl), ih]

/-- Multiplication of black labels, returning no black product if a red is present. -/
def mulBlack [Mul S] (x y : Option S) : Option S := Option.map₂ (· * ·) x y

/-- Left-to-right product of a pure black word. Starting at its first label
avoids any ambient unit assumption. A word containing red gives `none`. -/
def blackProduct [Mul S] (W : Word S) : Option S := W.tail.foldl mulBlack W.head

@[simp] theorem blackProduct_one [Mul S] (x : Option S) : (one x).blackProduct = x := rfl

/-- On a list of black labels the product is exactly their left-associated
product in the ambient semigroup, in input order. -/
@[simp] theorem blackProduct_allBlack [Mul S] (s : S) (xs : List S) :
    blackProduct (⟨some s, xs.map some⟩ : Word S) = some (xs.foldl (· * ·) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (s * x)

private theorem mulBlack_assoc [Semigroup S] (x y z : Option S) :
    mulBlack (mulBlack x y) z = mulBlack x (mulBlack y z) := by
  cases x <;> cases y <;> cases z <;> simp [mulBlack, mul_assoc]

private theorem fold_mulBlack [Semigroup S] (xs : List (Option S)) (x y : Option S) :
    xs.foldl mulBlack (mulBlack x y) = mulBlack x (xs.foldl mulBlack y) := by
  induction xs generalizing y with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, mulBlack_assoc, ih]

@[simp] theorem blackProduct_append [Semigroup S] (U V : Word S) :
    (U.append V).blackProduct = mulBlack U.blackProduct V.blackProduct := by
  simp only [append, blackProduct, List.foldl_append, List.foldl_cons, fold_mulBlack]

private theorem fold_mulBlack_eq_none [Mul S] (xs : List (Option S)) (x : Option S) :
    xs.foldl mulBlack x = none ↔ x = none ∨ none ∈ xs := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, mulBlack, Option.map₂_eq_none_iff, List.mem_cons]
    tauto

theorem blackProduct_eq_none_iff [Mul S] (W : Word S) :
    W.blackProduct = none ↔ 0 < W.redCount := by
  rw [blackProduct, fold_mulBlack_eq_none, redCount, List.countP_pos_iff]
  have h (x : Option S) : x.isNone = true ↔ x = none := by cases x <;> simp
  simp only [h, exists_eq_right, List.mem_cons]
  exact or_congr eq_comm Iff.rfl

theorem redCount_eq_zero_of_blackProduct [Mul S] {W : Word S} {s : S}
    (hs : W.blackProduct = some s) : W.redCount = 0 := by
  by_contra hn
  have h := W.blackProduct_eq_none_iff.mpr (Nat.pos_of_ne_zero hn)
  simp [hs] at h

end TYSemigroups.Diagram.Word
