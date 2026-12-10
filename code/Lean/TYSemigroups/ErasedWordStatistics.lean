import TYSemigroups.MixedWordData
import TYSemigroups.MonoidWords

/-! The two statistics of Proposition 5E.3 on reduced monoid boundaries. -/
namespace TYSemigroups.Diagram.ErasedWord

variable {S : Type*} [Monoid S]

/-- Number of red letters in the reduced list. -/
def redCount (U : ErasedWord S) : ℕ :=
  (U.map Subtype.val).countP Option.isNone

/-- Ordered product of a pure black list, with value `some 1` at the empty list.
A red letter makes the product undefined. -/
def blackProduct (U : ErasedWord S) : Option S :=
  (U.map Subtype.val).foldl Word.mulBlack (some 1)

@[simp] theorem redCount_nil : redCount ([] : ErasedWord S) = 0 := rfl

@[simp] theorem blackProduct_nil : blackProduct ([] : ErasedWord S) = some 1 := rfl

/-- On a list of black letters this is precisely the usual ordered monoid product. -/
theorem blackProduct_of_black (U : ErasedWord S) (xs : List S)
    (hx : U.map Subtype.val = xs.map some) : blackProduct U = some xs.prod := by
  have fold (ys : List S) (s : S) :
      (ys.map some).foldl Word.mulBlack (some s) = some (s * ys.prod) := by
    induction ys generalizing s with
    | nil => simp
    | cons y ys ih =>
      change (ys.map some).foldl Word.mulBlack (some (s * y)) = some (s * (y * ys.prod))
      rw [ih, mul_assoc]
  rw [blackProduct, hx, fold, one_mul]

@[simp] theorem rep_redCount (U : ErasedWord S) : (rep U).redCount = redCount U := by
  cases U <;> rfl

@[simp] theorem rep_blackProduct (U : ErasedWord S) : (rep U).blackProduct = blackProduct U := by
  cases U with
  | nil => rfl
  | cons x xs =>
    have h : Word.mulBlack (some (1 : S)) x.val = x.val := by
      cases x.val <;> simp [Word.mulBlack]
    change (xs.map Subtype.val).foldl Word.mulBlack x.val =
      (xs.map Subtype.val).foldl Word.mulBlack (Word.mulBlack (some 1) x.val)
    rw [h]

end TYSemigroups.Diagram.ErasedWord
