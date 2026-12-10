import TYSemigroups.BraidingCounts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases

/-! §8G. Binary coordinates for every complex refinement and the resulting
braidings. Indices of the matrix use the fixed order on `Fin n`. -/

namespace TYSemigroups.QuadraticCoordinates
open scoped BigOperators Matrix
open Matrix
noncomputable section

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Labels (n : ℕ) := Multiplicative (Bits n)

variable {n : ℕ}

/-- The character of the additive group of the binary field. -/
def sign (t : ZMod 2) : ℂˣ := if t = 0 then 1 else -1

private lemma sign_injective : Function.Injective sign := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [sign]

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> norm_num [sign, show (1:ZMod 2)+1=0 by decide]

private theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h, sign_add, ih]

/-- The genuine TY bicharacter of a symmetric invertible binary matrix,
evaluated as the sign of the binary matrix pairing. -/
def bicharacter (B : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : B.IsSymm) (hu : IsUnit B) :
    TYBicharacter (Labels n) ℂ where
  pairing := {
    toFun := fun x => {
      toFun := fun y => sign (x.toAdd ⬝ᵥ B *ᵥ y.toAdd)
      map_one' := by change sign (_ ⬝ᵥ B *ᵥ (0 : Bits n)) = 1; simp
      map_mul' := by intro y z; change sign (_ ⬝ᵥ B *ᵥ (y.toAdd + z.toAdd)) = _
                     rw [Matrix.mulVec_add, dotProduct_add, sign_add] }
    map_one' := by ext y : 1; change sign ((0 : Bits n) ⬝ᵥ _) = 1; simp
    map_mul' := by intro x y; ext z : 1; change sign ((x.toAdd + y.toAdd) ⬝ᵥ _) = _
                   rw [add_dotProduct, sign_add]; rfl }
  symmetric x y := by
    change sign (x.toAdd ⬝ᵥ B *ᵥ y.toAdd) = sign (y.toAdd ⬝ᵥ B *ᵥ x.toAdd)
    rw [dotProduct_mulVec, ← B.mulVec_transpose, hs.eq, dotProduct_comm]
  nondegenerate x hx := by
    by_contra! h
    apply hx
    change x.toAdd = 0
    apply Matrix.vecMul_injective_of_isUnit hu
    funext i
    have eq := h (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))
    change sign (x.toAdd ⬝ᵥ B *ᵥ Pi.single i 1) = 1 at eq
    rw [dotProduct_mulVec, dotProduct_single_one] at eq
    simpa using sign_injective (eq.trans sign_zero.symm)

def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private def diagTerm (d x : ZMod 2) : ℂˣ := if d*x = 0 then 1 else iUnit

private theorem diagTerm_add (d x y : ZMod 2) :
    diagTerm d (x+y) = diagTerm d x * diagTerm d y * sign (d*x*y) := by
  apply Units.ext
  fin_cases d <;> fin_cases x <;> fin_cases y <;>
    norm_num [diagTerm, sign, iUnit, show (1:ZMod 2)+1=0 by decide, Complex.I_mul_I]

variable (B : Matrix (Fin n) (Fin n) (ZMod 2))

private def upper (x : Bits n) : ZMod 2 :=
  ∑ i, ∑ j ∈ Finset.Ioi i, B i j * x i * x j

private def cross (x y : Bits n) : ZMod 2 :=
  ∑ i, ∑ j ∈ Finset.Ioi i, B i j * (x i * y j + x j * y i)

private theorem upper_add (x y : Bits n) :
    upper B (x+y) = upper B x + upper B y + cross B x y := by
  unfold upper cross
  simp only [← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem gram (hs : B.IsSymm) (x y : Bits n) :
    x ⬝ᵥ B *ᵥ y = (∑ i, B i i * x i * y i) + cross B x y := by
  let f (i j : Fin n) := x i * (B i j * y j)
  have ioi (i : Fin n) : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext; simp
  have splitSum : (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + (∑ i, ∑ j ∈ Finset.Ioi i, f i j) +
        (∑ i, ∑ j ∈ Finset.Ioi i, f j i) := by
    have lo : (∑ i, ∑ j, if j < i then f i j else 0) =
        ∑ i, ∑ j ∈ Finset.Ioi i, f j i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, ioi]
    rw [← lo, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have diag : (∑ j, if j = i then f i j else 0) = f i i := by simp
    rw [← diag, ← ioi]
    change (∑ j, f i j) = (∑ j, if j = i then f i j else 0) +
      (∑ j ∈ Finset.univ.filter (i < ·), f i j) + _
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, ne_of_gt, ne_of_lt, not_lt_of_gt]
  change (∑ i, x i * ∑ j, B i j * y j) = _
  simp_rw [Finset.mul_sum]
  change (∑ i, ∑ j, f i j) = _
  rw [splitSum, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by dsimp [f]; ring
  · unfold cross
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [hs.apply i j]
    ring

/-- The diagonal product uses separate factors of i for each active diagonal.
The upper triangular polynomial and the linear term are evaluated modulo two. -/
def formula (ℓ x : Bits n) : ℂˣ :=
  (∏ i, diagTerm (B i i) (x i)) * sign (upper B x + ℓ ⬝ᵥ x)

/-- The integer exponent on `i` counts active diagonal entries before reducing
modulo two. Only the exponent on the sign is taken in the binary field. -/
theorem formula_powers (ℓ x : Bits n) :
    formula B ℓ x =
      iUnit ^ (∑ i, ((B i i) * x i).val) *
        (-1 : ℂˣ) ^ ((∑ i, ∑ j ∈ Finset.Ioi i, B i j * x i * x j) + ℓ ⬝ᵥ x).val := by
  have di (d t : ZMod 2) : diagTerm d t = iUnit ^ (d*t).val := by
    fin_cases d <;> fin_cases t <;> simp [diagTerm, ZMod.val_one]
  have si (t : ZMod 2) : sign t = (-1 : ℂˣ) ^ t.val := by
    fin_cases t <;> simp [sign, ZMod.val_one]
  simp only [formula, di, Finset.prod_pow_eq_pow_sum, si, upper]

variable (hs : B.IsSymm) (hu : IsUnit B)

/-- The refinement with the coordinate expression of Lemma 8G.1. -/
def refinement (ℓ : Bits n) : (bicharacter B hs hu).Refinement where
  q x := formula B ℓ x.toAdd
  twist x y := by
    change formula B ℓ (x.toAdd + y.toAdd) =
      formula B ℓ x.toAdd * formula B ℓ y.toAdd * sign (x.toAdd ⬝ᵥ B *ᵥ y.toAdd)
    simp only [formula, upper_add, gram B hs, dotProduct_add, Pi.add_apply, diagTerm_add,
      sign_add, sign_sum, Finset.prod_mul_distrib]
    ac_rfl

private theorem label_injective : Function.Injective (refinement B hs hu) := by
  intro l m h
  funext i
  have eq := congrArg (fun q : (bicharacter B hs hu).Refinement =>
    q.q (Multiplicative.ofAdd (Pi.single i 1))) h
  change formula B l (Pi.single i 1) = formula B m (Pi.single i 1) at eq
  simp only [formula, sign_add, dotProduct_single_one, mul_left_cancel_iff] at eq
  exact sign_injective eq

/-- Every refinement occurs once. The explicit forward map is `refinement`. -/
def refinementEquiv : Bits n ≃ (bicharacter B hs hu).Refinement := by
  classical
  let χ := bicharacter B hs hu
  let dual := Classical.choice (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Labels n) ℂ)
  let e := dual.toEquiv.symm.trans (χ.characterEquiv (refinement B hs hu 0))
  letI : Finite χ.Refinement := Finite.of_equiv (Labels n) e
  exact Equiv.ofBijective (refinement B hs hu) ((Nat.bijective_iff_injective_and_card _).2
    ⟨label_injective B hs hu, Nat.card_congr e⟩)

theorem existsUnique_formula (Q : (bicharacter B hs hu).Refinement) :
    ∃! ℓ : Bits n, ∀ x : Labels n, Q.q x = formula B ℓ x.toAdd := by
  let E := refinementEquiv B hs hu
  refine ⟨E.symm Q, ?_, ?_⟩
  · intro x
    exact congrArg (fun q : (bicharacter B hs hu).Refinement => q.q x) (E.apply_symm_apply Q).symm
  · intro l hl
    apply E.injective
    rw [E.apply_symm_apply]
    apply TYBicharacter.Refinement.ext
    exact funext (fun x => (hl x).symm)

end
end TYSemigroups.QuadraticCoordinates
