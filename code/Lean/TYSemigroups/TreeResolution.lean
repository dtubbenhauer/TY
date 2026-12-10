import TYSemigroups.FusionTree
import TYSemigroups.Splitting
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fintype.BigOperators

/-!
# Fixed-tree cancellation and completeness (Lemma 5C.2)

Assume the one-vertex projection/inclusion relations. Mapping a splitting
through an additive functor and then splitting each summand again constructs
the actual fusion and splitting maps for an arbitrary fixed tree.
-/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace TYSemigroups

variable {C : Type*} [Category C] [Preadditive C]

/-- Explicit mutually orthogonal summands whose projections resolve the identity. -/
structure Splitting {J : Type*} [Fintype J] (W : C) (X : J → C) where
  proj (j : J) : W ⟶ X j
  incl (j : J) : X j ⟶ W
  same (j : J) : incl j ≫ proj j = 𝟙 (X j)
  different {i j : J} (h : i ≠ j) : incl i ≫ proj j = 0
  complete : (∑ j, proj j ≫ incl j) = 𝟙 W

namespace Splitting

variable {I J : Type*} [Fintype I] [Fintype J] {W : C} {X : I → C}

/-- A single edge has one labelling. Its projection and inclusion are both identities. -/
def strand (W : C) : Splitting W (fun _ : PUnit.{u+1} => W) where
  proj _ := 𝟙 W
  incl _ := 𝟙 W
  same _ := Category.id_comp _
  different h := False.elim (h (Subsingleton.elim ..))
  complete := by simp

/-- Tensoring on either side is an application of this operation. -/
def map (d : Splitting W X) (F : C ⥤ C) [F.Additive] :
    Splitting (F.obj W) (fun i => F.obj (X i)) where
  proj i := F.map (d.proj i)
  incl i := F.map (d.incl i)
  same i := by rw [← F.map_comp, d.same, F.map_id]
  different h := by rw [← F.map_comp, d.different h, F.map_zero]
  complete := by simp_rw [← F.map_comp]; rw [← F.map_sum, d.complete, F.map_id]

/-- Split each summand of an existing decomposition. The new indices are
the choices in the outer and inner splittings. -/
def refine {Y : I → J → C} (d : Splitting W X) (e : ∀ i, Splitting (X i) (Y i)) :
    Splitting W (fun z : I × J => Y z.1 z.2) where
  proj z := d.proj z.1 ≫ (e z.1).proj z.2
  incl z := (e z.1).incl z.2 ≫ d.incl z.1
  same z := by
    simp only [Category.assoc]
    rw [← Category.assoc (d.incl _) (d.proj _), d.same, Category.id_comp, (e _).same]
  different := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    dsimp
    rw [Category.assoc, ← Category.assoc (d.incl i) (d.proj j)]
    by_cases hij : i = j
    · subst j
      rw [d.same, Category.id_comp, (e i).different (by intro hxy; exact h (hxy ▸ rfl))]
    · rw [d.different hij, zero_comp, comp_zero]
  complete := by
    rw [Fintype.sum_prod_type, ← d.complete]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, (d.proj i ≫ (e i).proj j) ≫ (e i).incl j ≫ d.incl i) = _
    simp_rw [Category.assoc, ← Category.assoc ((e i).proj _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, (e i).complete, Category.id_comp]

/-- Regroup a resolution by the value of its root label. This supplies the
root-indexed input to the splitting relation of Lemma 5B.7. -/
noncomputable def byRoot {B : Type*} [Fintype B] [DecidableEq B] (r : I → B) (V : B → C)
    (d : Splitting W (fun i => V (r i))) :
    ChannelResolution W V (fun b => {i // r i = b}) where
  proj b i := d.proj i.val ≫ eqToHom (congrArg V i.property)
  incl b i := eqToHom (congrArg V i.property.symm) ≫ d.incl i.val
  diagonal := by
    rintro _ ⟨i, rfl⟩
    simp [d.same]
  offDiagonal := by
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩ hij
    dsimp
    rw [Category.id_comp, ← Category.assoc, d.different (by
      intro e
      exact hij (Subtype.ext e)), zero_comp]
  otherRoot := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
    simp [d.different (fun e => h (congrArg r e))]
  resolution := by
    classical
    calc
      _ = ∑ b : B, ∑ j : {i // r i = b}, d.proj j.val ≫ d.incl j.val := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        rintro ⟨i, rfl⟩ _
        simp
      _ = ∑ i, d.proj i ≫ d.incl i := by
        rw [← Fintype.sum_sigma']
        exact (Equiv.sigmaFiberEquiv r).sum_comp (fun i => d.proj i ≫ d.incl i)
      _ = 𝟙 W := d.complete

end Splitting

namespace FusionTree

/-- The choice at a single vertex is finite whenever the group ideal is finite. -/
instance instFintypeFork (A : Type*) [Fintype A] (p q : Colour) : Fintype (Fork A p q) := by
  cases p <;> cases q <;> dsimp [Fork] <;> infer_instance

/-- The channel labels of a tree form a finite product over its internal vertices. -/
noncomputable instance instFintypeChoices (A : Type*) [Fintype A] {c : Colour} (t : Shape c) :
    Fintype (Choices A t) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype PUnit)
  | join l r hl hr =>
    exact inferInstanceAs (Fintype (Choices A l × Choices A r × Fork A _ _))

variable {A S : Type*} [Fintype A] [Mul S] (ι : A → S)
variable (V : (c : Colour) → Label S c → C) (T : C ⥤ C ⥤ C)

/-- Evaluate the tensor expression with exactly the indicated bracketing. -/
def wordObject : {c : Colour} → (t : Shape c) → Boundary S t → C
  | _, .leaf c, x => V c x
  | _, .join l r, b => (T.obj (wordObject l b.1)).obj (wordObject r b.2)

/-- Iterate the binary orthogonality and completeness relations (4A.3).
For a join, first map the left subtree through tensoring on the right,
then map the right subtree through tensoring on the left, then resolve
the two resulting root labels by the chosen binary vertex maps. -/
noncomputable def treeSplitting (addL : ∀ X, (T.obj X).Additive) (addR : ∀ X, (T.flip.obj X).Additive)
    (vertex : ∀ (p q) (x : Label S p) (y : Label S q),
      Splitting ((T.obj (V p x)).obj (V q y)) (fun a => V _ (fuseLabel ι p q x y a))) :
    {c : Colour} → (t : Shape c) → (b : Boundary S t) →
      Splitting (wordObject V T t b) (fun a : Choices A t => V c (root ι t b a))
  | _, .leaf c, b => Splitting.strand (V c b)
  | _, .join (p := p) (q := q) l r, b => by
    letI (X : C) : (T.obj X).Additive := addL X
    letI (X : C) : (T.flip.obj X).Additive := addR X
    let L := treeSplitting addL addR vertex l b.1
    let R := treeSplitting addL addR vertex r b.2
    exact (L.map (T.flip.obj (wordObject V T r b.2))).refine fun i =>
      (R.map (T.obj (V p (root ι l b.1 i)))).refine fun j =>
        vertex p q (root ι l b.1 i) (root ι r b.2 j)

end FusionTree
end TYSemigroups
