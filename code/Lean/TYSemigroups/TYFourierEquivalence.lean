import TYSemigroups.TYMonoidalComparison
import TYSemigroups.UnitalCategoricalFourier

/-! # Equivalences attached to normalized Fourier vertices
An arbitrary realization supplies its own parameters by the categorical
pentagon. The comparison functor is defined on all objects and morphisms.
-/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v w
variable {A : Type u} {B : Type w} {k : Type v}
  [CommGroup A] [Fintype A] [CommGroup B] [Fintype B] [Field k] [IsAlgClosed k]

abbrev fourierTable (χ : TYBicharacter A k) (τ : k) :=
  VertexGauge.RawCoefficients.normalized (fun a b => χ.pairing a b)
    (fun a b => χ.pairing a b) (χ.fourier τ)

/-- Choose fusion bases while keeping the actual category, strands, and
underlying additive comparison functor. -/
def withVertices (M : Realization.{c,d} A k)
    (v' : ∀ a b, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
    (L' : ∀ a, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
    (R' : ∀ a, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
    (sq' : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a)) :
    Realization.{c,d} A k :=
  { M with blackBlack := v', blackRed := L', redBlack := R', redSquare := sq' }

omit [Fintype A] [Fintype B] [IsAlgClosed k] in
theorem fourierTable_relabel {χ : TYBicharacter A k} {χ' : TYBicharacter B k}
    (τ : k) (f : A ≃* B) (h : ∀ a b, χ'.value (f a) (f b) = χ.value a b) :
    (fourierTable χ' τ).relabel f = fourierTable χ τ := by
  apply (χ'.relabel_fourier_table τ f).trans
  have he : χ'.pullbackEquiv f = χ := by
    have hh : (χ'.pullbackEquiv f).pairing = χ.pairing :=
      MonoidHom.ext fun a => MonoidHom.ext fun b => Units.ext (h a b)
    cases χ
    cases z : χ'.pullbackEquiv f
    rw [z] at hh
    cases hh
    rfl
  rw [he]

/-- Sufficiency in (4E.11) for any two actual realizations in Fourier
coordinates, allowing different underlying types for their label groups. -/
def monoidalOfIsometry (M : Realization.{c,d} A k) (N : Realization.{c',d'} B k)
    (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ : k)
    (hM : M.associatorTable = fourierTable χ τ)
    (hN : N.associatorTable = fourierTable χ' τ)
    (f : A ≃* B) (hχ : ∀ a b, χ'.value (f a) (f b) = χ.value a b) :
    (M.additiveEquivalence (N.reindex f)).functor.CoreMonoidal := by
  apply monoidalOfRelabelledTable
  rw [hM, hN, fourierTable_relabel τ f hχ]

/-- Recognition from the fusion rules, in a form that can be applied to
any target with the extracted coefficient table. -/
theorem exists_fourier_comparison (M : Realization.{c,d} A k) :
    ∃ (v' : ∀ a b, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
      (L' : ∀ a, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
      (R' : ∀ a, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
      (sq' : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a))
      (χ : TYBicharacter A k) (τ : k),
      BlackAssociator.UnitVertices (fun a : A => M.strand (some a))
        (M.strand none) v' L' R' M.unit ∧
      (Fintype.card A : k)*τ^2=1 ∧
      (M.withVertices v' L' R' sq').associatorTable = fourierTable χ τ ∧
      ∀ (N : Realization.{c',d'} A k), N.associatorTable = fourierTable χ τ →
        Nonempty (M.additiveEquivalence N).functor.CoreMonoidal := by
  obtain ⟨v',L',R',sq',χ,τ,u,n,tab⟩ := exists_unital_categorical_fourier_data (k:=k)
    M.strand M.blackBlack M.blackRed M.redBlack M.redSquare M.labels M.unit
  let M' := M.withVertices v' L' R' sq'
  have table : M'.associatorTable = fourierTable χ τ := tab
  refine ⟨v',L',R',sq',χ,τ,u,n,table,?_⟩
  intro N hn
  exact ⟨M'.monoidalOfTable N (table.trans hn.symm)⟩

end
end TYSemigroups.TYChannels.Realization
