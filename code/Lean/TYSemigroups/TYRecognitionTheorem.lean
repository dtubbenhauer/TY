import TYSemigroups.TYFourierEquivalence
import TYSemigroups.TYModelCoordinatesTable

/-! # Theorem 4E.10: realization by the presented diagram category -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d u v w
variable {A : Type u} {B : Type w} {k : Type v}
    [CommGroup A] [CommGroup B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

/-- Every realization is equivalent, by the specified additive functor with
a coherent tensor comparison, to the actual model of its extracted data.
The unit-normal fusion bases and all eight coefficients are included. -/
theorem realizeFourierModel (M : Realization.{c,d} A k) :
    ∃ (v' : ∀ a b : A, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
      (L' : ∀ a : A, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
      (R' : ∀ a : A, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
      (sq' : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a))
      (χ : TYBicharacter A k) (τ : k) (hn : (Fintype.card A : k) * τ^2 = 1),
      BlackAssociator.UnitVertices (fun a : A => M.strand (some a)) (M.strand none) v' L' R' M.unit ∧
      raw M.strand v' L' R' sq' M.labels = fourierTable χ τ ∧
      Nonempty (M.additiveEquivalence (diagram χ τ hn)).functor.CoreMonoidal := by
  obtain ⟨v',L',R',sq',χ,τ,un,hn,table,recognize⟩ :=
    exists_fourier_comparison.{c,d,max 1 u,max u v,u,v} M
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨hn⟩
  exact ⟨v',L',R',sq',χ,τ,hn,un,table,recognize _ (DiagramModel.raw_diagram χ (τ:=τ))⟩

/-- Relabelling all fusion vertices along an isometry gives the sufficient
direction of (4E.11) for the presented diagrams. -/
theorem diagram_equivalence_of_isometry
    (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (hn : (Fintype.card A : k)*τ^2=1) (hn' : (Fintype.card B : k)*τ'^2=1)
    (f : A ≃* B) (hχ : ∀ a b, χ'.value (f a) (f b) = χ.value a b) (hτ : τ'=τ) :
    ∃ E : (diagram χ τ hn).C ≌ (diagram χ' τ' hn').C,
      E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal := by
  subst τ'
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨hn⟩
  letI : Fact ((Fintype.card B : k)*τ^2=1) := ⟨hn'⟩
  let M := diagram χ τ hn
  let N := diagram χ' τ hn'
  exact ⟨M.additiveEquivalence (N.reindex f), inferInstanceAs (M.additiveEquivalence (N.reindex f)).functor.Additive,
    inferInstanceAs ((M.additiveEquivalence (N.reindex f)).functor.Linear k),
    ⟨monoidalOfIsometry M N χ χ' τ (DiagramModel.raw_diagram χ (τ:=τ))
      (DiagramModel.raw_diagram χ' (τ:=τ)) f hχ⟩⟩

end

noncomputable section
universe u₁ v₁ c₁ d₁
variable {G : Type u₁} {K : Type v₁} [Group G] [Fintype G] [Field K] [IsAlgClosed K]

/-- Recognition starting with an arbitrary finite group. Commutativity of
the original multiplication and normalization are consequences of fusion. -/
theorem recognizeFusionRules (M : Realization.{c₁,d₁} G K) :
    ∃ h : ∀ a b : G, a*b=b*a,
      letI : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
      ∃ (χ : TYBicharacter G K) (τ : K) (hn : (Fintype.card G : K)*τ^2=1),
        Nonempty (M.additiveEquivalence (diagram χ τ hn)).functor.CoreMonoidal := by
  have h := M.necessary.1
  refine ⟨h, ?_⟩
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
  obtain ⟨_,_,_,_,χ,τ,hn,_,_,comparison⟩ := realizeFourierModel M
  exact ⟨χ,τ,hn,comparison⟩

end
end TYSemigroups.TYChannels.Realization
