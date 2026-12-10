import TYSemigroups.ThreeRed
import Mathlib.Data.Fin.Tuple.Basic

/-! Clock and shift matrices in the prefix order of Lemma 6B.3. -/

namespace TYSemigroups.RedClock

abbrev Path (A : Type*) (r : ℕ) := Fin r → A
abbrev Blocks (k J A : Type*) (r : ℕ) := J → Matrix (Path A r) (Path A r) k

variable {A k J : Type*} [CommGroup A] [Fintype A] [Field k]

/-- Prefix zero has label (1_A); after all free prefixes the even case has its fixed root. -/
def prefixLabel {r : ℕ} (t : A) (a : Path A r) : ℕ → A
  | 0 => 1
  | j+1 => if h : j < r then a ⟨j,h⟩ else t

/-- Clock: the diagonal character of a chosen channel label. -/
noncomputable def clock {r : ℕ} (χ : TYBicharacter A k) (f : J → Path A r → A) (x : A) :
    Blocks k J A r := by
  classical
  exact fun t => Matrix.diagonal (fun a => χ.value x (f t a))

/-- A matrix with a single 1 per column moving the indicated free prefix. -/
noncomputable def shift {r : ℕ} (i : Fin r) (x : A) : Blocks k J A r := by
  classical
  exact fun _ row col => if row = Function.update col i (x⁻¹ * col i) then 1 else 0

/-- Site index starts at zero: even indices are clocks and odd indices are shifts. -/
noncomputable def operator {n r : ℕ} (χ : TYBicharacter A k) (endpoint : J → A)
    (i : Fin n) (x : A) : Blocks k J A r :=
  if i.val % 2 = 0 then clock χ
    (fun t a => (prefixLabel (endpoint t) a (i.val/2))⁻¹ * prefixLabel (endpoint t) a (i.val/2+1)) x
  else if h : i.val / 2 < r then shift ⟨i.val/2,h⟩ x else 0

/-- The odd power has one root and (r) independent prefix coordinates. -/
noncomputable def oddOp (χ : TYBicharacter A k) (r : ℕ) (i : Fin (2*r)) (x : A) :
    Matrix (Path A r) (Path A r) k :=
  operator χ (fun _ : PUnit.{1} => (1 : A)) i x PUnit.unit

/-- The positive even power has one block for each fixed endpoint and (r) free prefixes. -/
noncomputable def evenOp (χ : TYBicharacter A k) (r : ℕ) (i : Fin (2*r+1)) (x : A) :
    Blocks k A A r := operator χ id i x

end TYSemigroups.RedClock
