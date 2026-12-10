import TYSemigroups.BlackGradedSums
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Black tensor powers and the product-count recurrence in §2E

The recursion parameter `n` in `power` counts the tensors *after* the
first one. Its value zero denotes one strand. The empty monoid word has
a separate product and its own degree-one copy. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {S k : Type*} [Semigroup S] [Fintype S] [Field k]

/-- The ordered product of a positive tuple, read from left to right. -/
def product : (n : ℕ) → (Fin (n+1) → S) → S
  | 0, w => w 0
  | n+1, w => product n (Fin.init w) * w (Fin.last _)

abbrev Tuples (S : Type*) [Semigroup S] (n : ℕ) (t : S) := {w : Fin (n+1) → S // product n w = t}

def count (n : ℕ) (t : S) : ℕ := Fintype.card (Tuples S n t)

theorem count_one (t : S) : count 0 t = 1 := by
  let e : Tuples S 0 t ≃ PUnit.{1} := {
    toFun := fun _ => .unit
    invFun := fun _ => ⟨fun _ => t,rfl⟩
    left_inv := fun w => Subtype.ext (funext (fun i => by rw [show i = 0 from @Subsingleton.elim (Fin 1) inferInstance i 0]; exact w.property.symm))
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans Fintype.card_punit

/-- The prefix's root and the last letter split off without dividing or
assuming translations are injective. -/
def lastLetterEquiv (n : ℕ) (t : S) :
    Tuples S (n+1) t ≃ Σ p : {p : S × S // p.1*p.2 = t}, Tuples S n p.1.1 where
  toFun w := ⟨⟨(product n (Fin.init w.val),w.val (Fin.last _)),w.property⟩,⟨Fin.init w.val,rfl⟩⟩
  invFun x := ⟨Fin.snoc x.2.val x.1.val.2, by simp only [product, Fin.init_snoc, Fin.snoc_last, x.2.property, x.1.property]⟩
  left_inv w := Subtype.ext (Fin.snoc_init_self w.val)
  right_inv := by
    rintro ⟨⟨⟨s,r⟩,h⟩,⟨w,g⟩⟩
    change product n w = s at g
    subst s
    apply Sigma.ext
    · apply Subtype.ext
      exact Prod.ext (congrArg (product n) (Fin.init_snoc (α := fun _ => S) r w)) (Fin.snoc_last (α := fun _ => S) r w)
    · apply (Subtype.heq_iff_coe_eq _).mpr
      · exact Fin.init_snoc (α := fun _ => S) r w
      · intro z; simp only [Fin.init_snoc]

theorem count_succ (n : ℕ) (t : S) :
    count (n+1) t = ∑ p : {p : S × S // p.1*p.2=t}, count n p.1.1 := by
  rw [count, Fintype.card_congr (lastLetterEquiv n t), Fintype.card_sigma]
  rfl

/-- The direct sum of all simple black lines. Indices are small even when
the original finite semigroup lives in a large universe. -/
def allLines : Space S k where
  ι := Fin (Fintype.card S)
  X i := ⟨(Fintype.equivFin S).symm i⟩

variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)
def power : ℕ → Space S k
  | 0 => allLines
  | n+1 => (semigroupal ω hω).tensor (power n) allLines

/-- The actual summands of the indicated tensor power are precisely the
ordered label-tuples, including distinct tuples with equal product. -/
def tupleEquiv : (n : ℕ) → (power ω hω n).ι ≃ (Fin (n+1) → S)
  | 0 => (Fintype.equivFin S).symm.trans {
      toFun := fun a _ => a
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext (fun i => congrArg f (@Subsingleton.elim (Fin 1) inferInstance _ i)) }
  | n+1 => ((tupleEquiv n).prodCongr (Fintype.equivFin S).symm).trans {
      toFun := fun x => Fin.snoc x.1 x.2
      invFun := fun w => (Fin.init w,w (Fin.last _))
      left_inv := by intro x; simp
      right_inv := Fin.snoc_init_self }

theorem tupleEquiv_degree (n : ℕ) (i : (power ω hω n).ι) :
    ((power ω hω n).X i).degree = product n (tupleEquiv ω hω n i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases i with ⟨x,y⟩
    change ((power ω hω n).X x).degree * _ =
      product n (Fin.init (Fin.snoc (α := fun _ => S) (tupleEquiv ω hω n x) ((Fintype.equivFin S).symm y))) *
        (Fin.snoc (tupleEquiv ω hω n x) ((Fintype.equivFin S).symm y) : Fin ((n+1)+1) → S) (Fin.last _)
    rw [Fin.init_snoc, Fin.snoc_last, ih]
    rfl

def degreeTupleEquiv (n : ℕ) (t : S) :
    {i : (power ω hω n).ι // ((power ω hω n).X i).degree=t} ≃ Tuples S n t :=
  (tupleEquiv ω hω n).subtypeEquiv (fun i => by rw [tupleEquiv_degree])

end
end TYSemigroups.BlackGraded.Powers
