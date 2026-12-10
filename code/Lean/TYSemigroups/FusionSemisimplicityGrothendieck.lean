import TYSemigroups.FusionSemisimplicityFactors
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Recognizing a red-square decomposition from its Grothendieck class

The Grothendieck group is the free abelian group on objects modulo
isomorphisms and short exact sequences. For a finite-length abelian category,
we construct the multiplicity homomorphisms by Jordan–Hölder and use them
to recover the promised filtration from an equality of classes. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity
noncomputable section
namespace Grothendieck
variable (C : Type*) [Category C] [Abelian C]

/-- The standard isomorphism and exact-sequence relations. Every short exact
sequence is isomorphic on the left to the kernel of its epimorphism. -/
inductive Relation : FreeAbelianGroup C → Prop
  | iso {X Y : C} (e : X ≅ Y) : Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | exactSeq {X Y : C} (p : X ⟶ Y) [Epi p] :
      Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of (kernel p) - FreeAbelianGroup.of Y)

abbrev K0 := FreeAbelianGroup C ⧸ AddSubgroup.closure {x | Relation C x}

variable {C}
def classOf (X : C) : K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

variable {L : Type*} (B : L → C) [∀ a, Simple (B a)]
variable (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
variable (finiteLength : ∀ X : C, ∃ s, Factors B X s)

/-- The finite-length hypothesis is the existence of a filtration by the
specified simple representatives for each object. -/
def factors (X : C) := Classical.choose (finiteLength X)

omit [∀ a, Simple (B a)] in
theorem factors_spec (X : C) : Factors B X (factors B finiteLength X) := Classical.choose_spec _

include distinct in
theorem factors_iso {X Y : C} (e : X ≅ Y) :
    factors B finiteLength X = factors B finiteLength Y :=
  (factors_spec B finiteLength X).unique distinct ((factors_spec B finiteLength Y).ofIso e)

include distinct in
theorem factors_exact {X Y : C} (p : X ⟶ Y) [Epi p] :
    factors B finiteLength X = factors B finiteLength (kernel p) + factors B finiteLength Y :=
  (factors_spec B finiteLength X).unique distinct
    (Factors.extension p (factors_spec B finiteLength _) (factors_spec B finiteLength _))

omit [∀ a, Simple (B a)] in
private theorem factor_simple (a : L) : Factors B (B a) {a} := by
  rw [← Multiset.cons_zero]
  apply Factors.step (𝟙 (B a)) inferInstance
  apply Factors.zero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι (𝟙 (B a)))).mp
  simpa using kernel.condition (𝟙 (B a))

open scoped Classical in
/-- Multiplicity of a fixed simple in a virtual object. -/
def multiplicity (distinct : ∀ {a b}, (B a ≅ B b) → a = b) (finiteLength : ∀ X : C, ∃ s, Factors B X s) (a : L) : K0 C →+ ℤ := by
  let f := FreeAbelianGroup.lift (fun X : C => ((factors B finiteLength X).count a : ℤ))
  apply QuotientAddGroup.lift _ f
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change Relation C x at hx
  change f x = 0
  cases hx with
  | iso e => simp [f, factors_iso B distinct finiteLength e]
  | exactSeq p =>
    simp only [map_sub, f, FreeAbelianGroup.lift.of]
    rw [factors_exact B distinct finiteLength p, Multiset.count_add, Nat.cast_add]
    abel

open scoped Classical in
theorem multiplicity_class (a : L) (X : C) :
    multiplicity B distinct finiteLength a (classOf X) = ((factors B finiteLength X).count a : ℤ) := by
  exact FreeAbelianGroup.lift.of (fun Y : C => ((factors B finiteLength Y).count a : ℤ)) X

def classSum (s : Multiset L) : K0 C := (s.map (fun a => classOf (B a))).sum

open scoped Classical in
theorem multiplicity_sum (a : L) (s : Multiset L) :
    multiplicity B distinct finiteLength a (classSum B s) = (s.count a : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [classSum]
  | cons b s ih =>
    have eq := (factors_spec B finiteLength (B b)).unique distinct (factor_simple B b)
    simp only [classSum, Multiset.map_cons, Multiset.sum_cons, map_add] at ih ⊢
    by_cases hab : a = b
    · subst b; simp [multiplicity_class, eq, Multiset.count_cons, ih, add_comm]
    · simp [multiplicity_class, eq, Multiset.count_cons, ih, hab, Ne.symm hab]

include distinct finiteLength in
/-- Equality to a positive combination of simple classes gives a filtration
with exactly those factors; it is not an isomorphism assumption. -/
theorem factors_of_class {X : C} {s : Multiset L} (h : classOf X = classSum B s) : Factors B X s := by
  classical
  have eq : factors B finiteLength X = s := by
    apply Multiset.ext.mpr
    intro a
    have e := congrArg (multiplicity B distinct finiteLength a) h
    rw [multiplicity_class, multiplicity_sum] at e
    exact_mod_cast e
  rw [← eq]
  exact factors_spec B finiteLength X

omit [∀ a, Simple (B a)] in
private theorem restrict_labels {J : Type*} {X : C} (j : J → L) {t : Multiset L} (F : Factors B X t)
    {s : Multiset J} (hs : s.map j = t) : Factors (fun a => B (j a)) X s := by
  classical
  induction F generalizing s with
  | zero hX =>
    have eq : s = 0 := by simpa using hs
    subst s; exact .zero hX
  | @step X b t q ep rest ih =>
    obtain ⟨a,ha,rfl,h⟩ := (Multiset.map_eq_cons j s t b).mpr hs
    rw [← Multiset.cons_erase ha]
    exact .step q ep (ih h)

variable {A : Type*} [Group A] [Fintype A] [MonoidalCategory C] [RightRigidCategory C]
/-- Proposition 4E.14. The inputs on tensor products are equations in K₀ of
the ambient abelian category. No semisimplicity or splitting of the red
square is assumed. -/
theorem redSquare_of_grothendieck (X : Option A → C) [∀ x, Simple (X x)]
    [HasBiproduct (fun a : A => X (some a))]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a))) :
    Nonempty (X none ⊗ X none ≅ ⨁ fun a : A => X (some a)) := by
  let B' := fun a : A => X (some a)
  letI : ∀ a, Simple (B' a) := fun a => inferInstanceAs (Simple (X (some a)))
  apply redSquare_splits (B := B') (X none) (fun e => Option.some.inj (labels e))
  · intro a b
    apply Factors.single_iso (B := X) (a := some (a*b))
    apply factors_of_class X labels length
    simpa [classSum] using bb a b
  · intro a
    apply Factors.single_iso (B := X) (a := none)
    apply factors_of_class X labels length
    simpa [classSum] using bm a
  · apply restrict_labels X (fun a : A => some a) (t := (Finset.univ : Finset A).val.map some) _ rfl
    apply factors_of_class X labels length
    rw [mm, classSum, Multiset.map_map]
    rfl

end Grothendieck
end
end TYSemigroups.FusionSemisimplicity
