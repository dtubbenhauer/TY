import TYSemigroups.TYRecognitionTheorem
import TYSemigroups.TYParameterClassification

/-! # The equivalence criterion (4E.11) -/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
variable {A B k : Type*} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

/-- Two actual diagram models are linearly monoidally equivalent if and only
if a group isometry carries the bicharacter across and the two τ's agree.
The functor on the left can be any linear strong monoidal equivalence. -/
theorem classifyData (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (hn : (Fintype.card A : k)*τ^2=1) (hn' : (Fintype.card B : k)*τ'^2=1) :
    (∃ E : (diagram χ τ hn).C ≌ (diagram χ' τ' hn').C,
      E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal) ↔
    ∃ f : A ≃* B, (∀ a b, χ'.value (f a) (f b)=χ.value a b) ∧ τ'=τ := by
  refine ⟨diagram_isometry_of_equivalence χ χ' τ τ' hn hn', ?_⟩
  rintro ⟨f,hχ,hτ⟩
  exact diagram_equivalence_of_isometry χ χ' τ τ' hn hn' f hχ hτ

theorem classify_one_channel [Subsingleton A]
    (χ χ' : TYBicharacter A k) (τ τ' : k)
    (hn : (Fintype.card A : k)*τ^2=1) (hn' : (Fintype.card A : k)*τ'^2=1) :
    (∃ E : (diagram χ τ hn).C ≌ (diagram χ' τ' hn').C,
      E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal) ↔ τ'=τ := by
  rw [classifyData]
  constructor
  · rintro ⟨_,_,h⟩; exact h
  · intro h
    refine ⟨MulEquiv.refl _, ?_, h⟩
    intro a b
    rw [Subsingleton.elim a 1]
    simp

end
end TYSemigroups.TYChannels.Realization
