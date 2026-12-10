import TYSemigroups.TYAdditiveRealization
import TYSemigroups.UnitalCategoricalFourier
import TYSemigroups.TYEquivalenceLabels

/-! The two outstanding classification statements of Theorem 4E.10.
These definitions typecheck their statements. Neither definition is a proof
of the proposition it defines. They are outside the library root. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TYSemigroups
namespace OpenTargets
open TYChannels VertexGauge
universe c d u w v
variable {A : Type u} {B : Type w} {k : Type v}
    [CommGroup A] [CommGroup B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

/-- Equip the explicit strand-preserving additive equivalence with a strong
monoidal structure for the Fourier parameters extracted in the same unital basis. -/
def realizeFourierModel (M : Realization.{c,d} A k) : Prop :=
  ∃ (v' : ∀ a b : A, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
    (L' : ∀ a : A, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
    (R' : ∀ a : A, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
    (sq' : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a))
    (χ : TYBicharacter A k) (τ : k) (hn : (Fintype.card A : k) * τ^2 = 1),
    BlackAssociator.UnitVertices (fun a : A => M.strand (some a)) (M.strand none) v' L' R' M.unit ∧
    raw M.strand v' L' R' sq' M.labels = RawCoefficients.normalized
      (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ) ∧
    Nonempty (M.additiveEquivalence (Realization.diagram χ τ hn)).functor.CoreMonoidal

/-- Compare all linear monoidal equivalences of the two actual models. -/
def classifyData (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (h : (Fintype.card A : k) * τ^2 = 1) (h' : (Fintype.card B : k) * τ'^2 = 1) : Prop :=
  (∃ E : (Realization.diagram χ τ h).C ≌ (Realization.diagram χ' τ' h').C,
    E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal) ↔
  ∃ f : A ≃* B, (∀ a b, χ'.value (f a) (f b) = χ.value a b) ∧ τ' = τ

#check realizeFourierModel
#check classifyData
end OpenTargets
