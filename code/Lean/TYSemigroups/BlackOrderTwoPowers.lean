import TYSemigroups.BlackPowerCells
import TYSemigroups.BlackGaugeOrderTwo
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Matrix.Unique

/-! # The two order-two black examples (2E.11)
The parameter n counts the strands after the first. Both decompositions
are algebra equivalences from the original graded endomorphism algebra. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {k : Type*} [Field k]

/-- In a group the last letter is forced by the prefix and the target. -/
theorem group_count {G : Type*} [Group G] [Fintype G] (n : ℕ) (t : G) :
    count n t = (Fintype.card G)^n := by
  induction n generalizing t with
  | zero => rw [count_one,pow_zero]
  | succ n ih =>
    let eq : {p : G × G // p.1*p.2=t} ≃ G := {
      toFun p := p.val.1
      invFun g := ⟨(g,g⁻¹*t),by simp⟩
      left_inv := by rintro ⟨⟨a,b⟩,rfl⟩; simp
      right_inv _ := rfl }
    rw [count_succ]
    simp only [ih,Finset.sum_const, Finset.card_univ, Fintype.card_congr eq, nsmul_eq_mul]
    rw [pow_succ,mul_comm]; rfl

/-- Sum over roots counts every tuple exactly once. -/
theorem total_count {S : Type*} [Semigroup S] [Fintype S] (n : ℕ) :
    ∑ t : S, count n t = (Fintype.card S)^(n+1) := by
  have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv (product (S:=S) n))
  simpa only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,count] using eq

/-- The empty tensor in the monoid model has one incoming column at the
global identity and none at any other degree, including any distinct
proper-ideal identity. -/
theorem emptyPowerColumn_finrank {T : Type*} [Monoid T] (ω : T → T → T → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω) (t : T) :
    letI := BlackGraded.monoidal ω hω hn
    Module.finrank k (strand t ⟶ 𝟙_ (Space T k)) =
      if t=1 then 1 else 0 := by
  change Module.finrank k (Column (strand (k:=k) (1:T)) t) = _
  rw [(columnCoordinates _ _).finrank_eq, Module.finrank_fintype_fun_eq_card]
  by_cases h : t=1
  · subst t
    rw [if_pos rfl]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨PUnit.unit,rfl⟩,fun x => Subtype.ext (@Subsingleton.elim PUnit inferInstance x.val PUnit.unit)⟩
  · rw [if_neg h]
    letI : IsEmpty (Fiber (strand (k:=k) (1:T)) t) := ⟨fun i => h i.property.symm⟩
    exact Fintype.card_eq_zero

namespace OrderTwo
abbrev G := BlackCocycle.OrderTwo.GroupTwo
abbrev E := WithOne PUnit.{1}
abbrev g : G := Multiplicative.ofAdd (1 : ZMod 2)
abbrev e : E := ↑(1 : PUnit)

instance : Fintype E := inferInstanceAs (Fintype (Option PUnit.{1}))

theorem group_sizes (n : ℕ) (a : G) : count n a = 2^n := by
  rw [group_count]
  rfl

private theorem e_cases (x : E) : x = 1 ∨ x=e := by cases x with
  | none => exact Or.inl rfl
  | some a => cases a; exact Or.inr rfl

private theorem ee_ne : e ≠ 1 := fun h => Option.noConfusion h

theorem idempotent_unit_size (n : ℕ) : count n (1:E) = 1 := by
  induction n with
  | zero => exact count_one _
  | succ n ih =>
    rw [count_succ, Finset.sum_eq_single (⟨(1,1),one_mul 1⟩ : {p : E × E // p.1*p.2=1})]
    · exact ih
    · rintro ⟨⟨x,y⟩,h⟩ _ hn
      obtain rfl|rfl := e_cases x <;> obtain rfl|rfl := e_cases y
      · exact (hn rfl).elim
      all_goals exact (ee_ne h).elim
    · simp

theorem idempotent_sizes (n : ℕ) : count n (1:E) = 1 ∧ count n e = 2^(n+1)-1 := by
  refine ⟨idempotent_unit_size n,?_⟩
  have total := total_count (S:=E) n
  have all : (Finset.univ : Finset E) = {1,e} := by
    ext x; simp [e_cases x]
  rw [all,Finset.sum_insert (by simp [Ne.symm ee_ne]),Finset.sum_singleton,idempotent_unit_size] at total
  change 1 + count n e = 2^(n+1) at total
  omega

private def pairAlg {S : Type*} (B : S → Type*) [∀ t, Semiring (B t)] [∀ t, Algebra k (B t)]
    {a b : S} (hab : a ≠ b) (all : ∀ t : S, t=a ∨ t=b)
    {P Q : Type*} [Semiring P] [Semiring Q] [Algebra k P] [Algebra k Q]
    (p : B a ≃ₐ[k] P) (q : B b ≃ₐ[k] Q) : ((t : S) → B t) ≃ₐ[k] P × Q := by
  let f := (p.toAlgHom.comp (Pi.evalAlgHom k B a)).prod (q.toAlgHom.comp (Pi.evalAlgHom k B b))
  refine AlgEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h; funext t
    obtain rfl|rfl := all t
    · exact p.injective (congrArg Prod.fst h)
    · exact q.injective (congrArg Prod.snd h)
  · rintro ⟨x,y⟩
    refine ⟨Pi.single a (p.symm x) + Pi.single b (q.symm y),Prod.ext ?_ ?_⟩ <;>
      simp [f, Pi.single_eq_of_ne, hab, Ne.symm hab]

private def reindex {S : Type*} [Semigroup S] [Fintype S] (n : ℕ) (t : S) (m : ℕ) (h : count n t=m) :
    Matrix (Tuples S n t) (Tuples S n t) k ≃ₐ[k] Matrix (Fin m) (Fin m) k :=
  Matrix.reindexAlgEquiv k k ((Fintype.equivFin _).trans (finCongr h))

private def finOneBlock : Matrix (Fin 1) (Fin 1) k ≃ₐ[k] k :=
  AlgEquiv.ofLinearEquiv Matrix.uniqueLinearEquiv
    (by change (1 : Matrix (Fin 1) (Fin 1) k) 0 0=1; simp)
    (by intro a b; change (a*b) 0 0 = a 0 0*b 0 0; simp [Matrix.mul_apply])

private abbrev tupleMatrices (A : Type*) [Semigroup A] [Fintype A] (n : ℕ) (t : A) :=
  Matrix (Tuples A n t) (Tuples A n t) k

private def twoBlocks {T : Type*} [Semigroup T] [Fintype T] (ω : T → T → T → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (n : ℕ) (a b : T)
    (hne : a ≠ b) (all : ∀ t, t=a ∨ t=b) (m : ℕ) (ha : count n a=m) (hb : count n b=m) :
    End (power ω hω n) ≃ₐ[k] Matrix (Fin m) (Fin m) k × Matrix (Fin m) (Fin m) k :=
  (powerBlocks ω hω n).trans (pairAlg (k:=k) (tupleMatrices (k:=k) T n) hne all
    (reindex n a m ha) (reindex n b m hb))

/-- The (n+1)-strand cyclic-group algebra is two equal square blocks. -/
def group_blocks (ω : G → G → G → kˣ) (hω : BlackCocycle.IsCocycle ω) (n : ℕ) :
    End (power ω hω n) ≃ₐ[k] Matrix (Fin (2^n)) (Fin (2^n)) k × Matrix (Fin (2^n)) (Fin (2^n)) k :=
  twoBlocks ω hω n 1 g (by change (0:ZMod 2) ≠ 1; decide)
    (by intro x; change x.toAdd=0 ∨ x.toAdd=1; exact (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) _)
    _ (group_sizes n 1) (group_sizes n g)

/-- The (n+1)-strand idempotent algebra has a scalar block and the block on
all tuples containing the nonunit idempotent. -/
def idempotent_blocks (ω : E → E → E → kˣ) (hω : BlackCocycle.IsCocycle ω) (n : ℕ) :
    End (power ω hω n) ≃ₐ[k] k × Matrix (Fin (2^(n+1)-1)) (Fin (2^(n+1)-1)) k :=
  (powerBlocks ω hω n).trans (pairAlg (k:=k) (tupleMatrices (k:=k) E n) (Ne.symm ee_ne) e_cases
    ((reindex n 1 1 (idempotent_unit_size n)).trans finOneBlock)
    (reindex n e _ (idempotent_sizes n).2))

end OrderTwo
end
end TYSemigroups.BlackGraded.Powers
