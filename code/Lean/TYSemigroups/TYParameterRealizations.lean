import TYSemigroups.TYParameterRecognition
import TYSemigroups.TYFourierEquivalence

/-! # A classification criterion between arbitrary TY realizations

Both input categories can have arbitrary chosen binary bases. The comparison
uses their intrinsic contractions, and the conclusion quantifies over all
linear strong monoidal equivalences. -/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u w v
variable {A : Type u} {B : Type w} {k : Type v} [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

private theorem equivalence_of_parameters [CommGroup A] [CommGroup B]
    (M : Realization.{c,d} A k) (N : Realization.{c',d'} B k) (f : A ≃* B)
    (hχ : ∀ a b, N.pairingValue (f a) (f b) = M.pairingValue a b) (hτ : N.unitValue=M.unitValue) :
    ∃ E : M.C ≌ N.C, E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal := by
  obtain ⟨⟨χ,τ⟩,v,L,R,s,hu,_,hM⟩ := M.existsUnique_fourier_data.exists
  obtain ⟨⟨χ',τ'⟩,w,L',R',s',hu',_,hN⟩ := N.existsUnique_fourier_data.exists
  obtain ⟨aM,tM⟩ := parameters_eq_fourier M v L R s χ τ hu hM
  obtain ⟨aN,tN⟩ := parameters_eq_fourier N w L' R' s' χ' τ' hu' hN
  have eqτ := tN.symm.trans (hτ.trans tM)
  change TYChannels.raw N.strand w L' R' s' N.labels = fourierTable χ' τ' at hN
  rw [eqτ] at hN
  let M' := M.withVertices v L R s
  let N' := N.withVertices w L' R' s'
  let E := M'.additiveEquivalence (N'.reindex f)
  have strong : E.functor.CoreMonoidal := M'.monoidalOfIsometry N' χ χ' τ hM hN f
    (fun a b => (aN (f a) (f b)).symm.trans ((hχ a b).trans (aM a b)))
  exact ⟨E,inferInstanceAs (M'.additiveEquivalence (N'.reindex f)).functor.Additive,
    inferInstanceAs ((M'.additiveEquivalence (N'.reindex f)).functor.Linear k),⟨strong⟩⟩

/-- The category-to-category criterion uses only the two intrinsic contractions
and the original label groups. Commutativity is deduced from the pentagon and
the fusion rules inside the sufficiency proof. -/
theorem classifyRealizations [Group A] [Group B] (M : Realization.{c,d} A k) (N : Realization.{c',d'} B k) :
    (∃ E : M.C ≌ N.C, E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal) ↔
    ∃ f : A ≃* B, (∀ a b, N.pairingValue (f a) (f b) = M.pairingValue a b) ∧ N.unitValue=M.unitValue := by
  constructor
  · rintro ⟨E,add,lin,⟨strong⟩⟩
    letI := add
    letI := lin
    letI := strong.toMonoidal
    exact ⟨M.inducedGroupEquiv N E,M.preservesParameters N E⟩
  · rintro ⟨f,hχ,hτ⟩
    letI : CommGroup A := { (inferInstance : Group A) with mul_comm := M.necessary.1 }
    letI : CommGroup B := { (inferInstance : Group B) with mul_comm := N.necessary.1 }
    exact equivalence_of_parameters M N f hχ hτ

end
end TYSemigroups.TYChannels.Realization
