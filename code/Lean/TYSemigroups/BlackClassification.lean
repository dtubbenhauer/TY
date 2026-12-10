import TYSemigroups.BlackSemisimpleRecognition
import TYSemigroups.BlackGaugeOnSums
import TYSemigroups.BraidingTransport

/-! # Testing an arbitrary black category against any prescribed cocycle
The recognition functor is built from representatives and their actual
multiplication vertices. The criterion allows every additive linear strong
semigroupal equivalence and recovers its permutation of simple objects. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Semigroupal
noncomputable section
variable {k C D J : Type*} [Field k] [Category C] [Category D] [Category J]
  [Preadditive C] [Preadditive D] [Preadditive J] [Linear k C] [Linear k D] [Linear k J]
  {P : Semigroupal C} {Q : Semigroupal D} {R : Semigroupal J}

def LinearlyEquivalent (P : Semigroupal C) (Q : Semigroupal D) :=
  ∃ E : P.Equivalence Q, E.underlying.functor.Additive ∧ E.underlying.functor.Linear k

theorem LinearlyEquivalent.trans (h : LinearlyEquivalent (k:=k) P Q)
    (g : LinearlyEquivalent (k:=k) Q R) : LinearlyEquivalent (k:=k) P R := by
  obtain ⟨E,hA,hL⟩ := h
  obtain ⟨F,gA,gL⟩ := g
  let K : P.Equivalence R := ⟨E.underlying.trans F.underlying,E.comparison.comp F.comparison⟩
  exact ⟨K, inferInstanceAs (E.underlying.functor ⋙ F.underlying.functor).Additive,
    inferInstanceAs ((E.underlying.functor ⋙ F.underlying.functor).Linear k)⟩

theorem LinearlyEquivalent.symm (h : LinearlyEquivalent (k:=k) P Q) :
    LinearlyEquivalent (k:=k) Q P := by
  obtain ⟨E,hA,hL⟩ := h
  exact ⟨E.backward, inferInstanceAs E.underlying.inverse.Additive,
    inferInstanceAs (E.underlying.inverse.Linear k)⟩
end
end TYSemigroups.Semigroupal

namespace TYSemigroups.BlackAssociator
open Semigroupal
noncomputable section
variable {S T k C : Type*} [Semigroup S] [Semigroup T] [Field k] [IsAlgClosed k]
  [Category C] [Preadditive C] [Linear k C] [HasKernels C] [HasFiniteBiproducts C]
  (P : Semigroupal C) (X : S → C) [∀ a, Simple (X a)]
  [∀ a, FiniteDimensional k (X a ⟶ X a)]
  (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
  (lin : TensorScalars P k) (add : P.Biadditive)
  (labels : ∀ {a b}, (X a ≅ X b) → a = b)
  (decomposes : ∀ Y : C, ∃ (n : ℕ) (f : Fin n → S), Nonempty ((⨁ fun i => X (f i)) ≅ Y))

include add labels decomposes in
/-- Theorem 2G.2 for the original category and any twisted target, with no
tensor-unit hypothesis on either side. -/
theorem classification_iff (η : BlackCocycle.Cocycle T kˣ) :
    LinearlyEquivalent (k:=k) P (BlackGraded.semigroupal η.val η.property) ↔
    ∃ f : S ≃* T, BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) =
      associatorClass P X v lin := by
  let ω : BlackCocycle.Cocycle S kˣ := ⟨_, coefficient_isCocycle P X v lin⟩
  have h : LinearlyEquivalent (k:=k) (BlackGraded.semigroupal ω.val ω.property) P :=
    ⟨semisimpleEquivalence P X v lin add labels decomposes,
      inferInstanceAs (realization (k:=k) P X add).Additive, inferInstanceAs ((realization (k:=k) P X add).Linear k)⟩
  constructor
  · intro e
    exact BlackGraded.Gauge.gradedEquivalence_iff.mp (h.trans e)
  · intro e
    exact h.symm.trans ((BlackGraded.Gauge.gradedEquivalence_iff (ω:=ω) (η:=η)).mpr e)
end
end TYSemigroups.BlackAssociator
