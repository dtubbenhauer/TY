import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-! The unital Temperley–Lieb algebra by generators and relations.
There are `d = n - 1` generators on `n` strands. -/
namespace TYSemigroups.TemperleyLieb

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] {d : ℕ}

structure Laws (δ : k) (U : Fin d → B) : Prop where
  quadratic (i) : U i * U i = δ • U i
  left (i j : Fin d) (h : i.val + 1 = j.val) : U i * U j * U i = U i
  right (i j : Fin d) (h : i.val + 1 = j.val) : U j * U i * U j = U j
  distant (i j : Fin d) (h : i.val + 1 < j.val) : U i * U j = U j * U i

private abbrev letter (k : Type*) [Field k] (i : Fin d) := FreeAlgebra.ι k i

inductive Rel (δ : k) (d : ℕ) : FreeAlgebra k (Fin d) → FreeAlgebra k (Fin d) → Prop
  | quadratic (i) : Rel δ d (letter k i * letter k i) (δ • letter k i)
  | left (i j : Fin d) (h : i.val + 1 = j.val) :
      Rel δ d (letter k i * letter k j * letter k i) (letter k i)
  | right (i j : Fin d) (h : i.val + 1 = j.val) :
      Rel δ d (letter k j * letter k i * letter k j) (letter k j)
  | distant (i j : Fin d) (h : i.val + 1 < j.val) :
      Rel δ d (letter k i * letter k j) (letter k j * letter k i)

/-- Presentation by number of generators. -/
abbrev Presented (δ : k) (d : ℕ) := RingQuot (Rel δ d)

/-- The Temperley–Lieb algebra on `n` strands. -/
abbrev TL (δ : k) (n : ℕ) := Presented δ (n - 1)

noncomputable def generator (δ : k) (i : Fin d) : Presented δ d :=
  RingQuot.mkAlgHom k (Rel δ d) (letter k i)

theorem generator_laws (δ : k) (d : ℕ) : Laws δ (generator (d := d) δ) := by
  constructor
  · intro i
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.quadratic (δ := δ) (d := d) i)
  · intro i j h
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.left (δ := δ) i j h)
  · intro i j h
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.right (δ := δ) i j h)
  · intro i j h
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.distant (δ := δ) i j h)

variable {δ : k} {U : Fin d → B}

private theorem respects (h : Laws δ U) :
    ∀ ⦃a b⦄, Rel δ d a b → FreeAlgebra.lift k U a = FreeAlgebra.lift k U b := by
  intro a b r
  cases r with
  | quadratic i => simpa [letter] using h.quadratic i
  | left i j a => simpa [letter] using h.left i j a
  | right i j a => simpa [letter] using h.right i j a
  | distant i j a => simpa [letter] using h.distant i j a

noncomputable def lift (h : Laws δ U) : Presented δ d →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k U, respects h⟩

@[simp] theorem lift_generator (h : Laws δ U) (i : Fin d) : lift h (generator δ i) = U i := by
  simp [lift, generator, letter]

theorem hom_ext {f g : Presented δ d →ₐ[k] B}
    (h : ∀ i, f (generator δ i) = g (generator δ i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  exact funext h

theorem lift_unique (h : Laws δ U) (f : Presented δ d →ₐ[k] B)
    (hf : ∀ i, f (generator δ i) = U i) : f = lift h :=
  hom_ext fun i => (hf i).trans (lift_generator h i).symm

end TYSemigroups.TemperleyLieb
