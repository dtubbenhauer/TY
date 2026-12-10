import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Recovering a group from its translations

The semigroup step common to Theorem 3B.2 and Lemma 3C.4. Nonemptiness
is essential. Finiteness is needed elsewhere to obtain the hypotheses,
but is unnecessary for the construction itself.
-/

namespace TYSemigroups

/-- A nonempty semigroup with bijective left and right translations is a group
under its original multiplication. -/
noncomputable def groupOfBijectiveTranslations {S : Type*} [Semigroup S] [Nonempty S]
    (left : ∀ a : S, Function.Bijective (fun x : S => a * x))
    (right : ∀ a : S, Function.Bijective (fun x : S => x * a)) : Group S := by
  let a : S := Classical.choice inferInstance
  let e : S := Classical.choose ((left a).2 a)
  have hae : a * e = a := Classical.choose_spec ((left a).2 a)
  letI : One S := ⟨e⟩
  letI : Inv S := ⟨fun x => Classical.choose ((right x).2 e)⟩
  apply Group.ofLeftAxioms mul_assoc
  · intro x
    apply (left a).1
    change a * (e * x) = a * x
    rw [← mul_assoc, hae]
  · intro x
    exact Classical.choose_spec ((right x).2 e)

end TYSemigroups
