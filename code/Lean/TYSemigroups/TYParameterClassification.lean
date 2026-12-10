import TYSemigroups.TYParameterRaw
import TYSemigroups.TYModelCoordinatesTable

/-! # The only-if direction of (4E.11) for the presented diagram models -/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
variable {A B k : Type*} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

theorem diagram_parameters (χ : TYBicharacter A k) (τ : k) (h : (Fintype.card A : k)*τ^2=1) :
    (∀ a b, (diagram χ τ h).pairingValue a b = χ.value a b) ∧ (diagram χ τ h).unitValue = τ := by
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨h⟩
  let M := diagram χ τ h
  exact parameters_of_normal_table M χ τ M.blackBlack M.blackRed M.redBlack M.redSquare
    (DiagramModel.raw_diagram χ (τ:=τ))

/-- Each linear strong monoidal equivalence of the actual diagrams determines
an isometry of their bicharacters and preserves the scalar at the unit channel. -/
theorem diagram_equivalence_preserves_data (χ : TYBicharacter A k) (χ' : TYBicharacter B k)
    (τ τ' : k) (h : (Fintype.card A : k)*τ^2=1) (h' : (Fintype.card B : k)*τ'^2=1)
    (E : (diagram χ τ h).C ≌ (diagram χ' τ' h').C)
    [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal] :
    (∀ a b, χ'.value (inducedGroupEquiv (diagram χ τ h) (diagram χ' τ' h') E a) (inducedGroupEquiv (diagram χ τ h) (diagram χ' τ' h') E b) = χ.value a b) ∧ τ'=τ := by
  obtain ⟨hχ,hτ⟩ := preservesParameters (diagram χ τ h) (diagram χ' τ' h') E
  obtain ⟨s₁,s₂⟩ := diagram_parameters χ τ h
  obtain ⟨t₁,t₂⟩ := diagram_parameters χ' τ' h'
  exact ⟨fun a b => (t₁ _ _).symm.trans ((hχ a b).trans (s₁ a b)), t₂.symm.trans (hτ.trans s₂)⟩

/-- Necessity in the original existential formulation, including the
one-channel case. The map of black groups is extracted from the functor. -/
theorem diagram_isometry_of_equivalence (χ : TYBicharacter A k) (χ' : TYBicharacter B k)
    (τ τ' : k) (h : (Fintype.card A : k)*τ^2=1) (h' : (Fintype.card B : k)*τ'^2=1)
    (H : ∃ E : (diagram χ τ h).C ≌ (diagram χ' τ' h').C,
      E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal) :
    ∃ f : A ≃* B, (∀ a b, χ'.value (f a) (f b)=χ.value a b) ∧ τ'=τ := by
  obtain ⟨E,add,lin,⟨strong⟩⟩ := H
  letI := add
  letI := lin
  letI := strong.toMonoidal
  exact ⟨inducedGroupEquiv (diagram χ τ h) (diagram χ' τ' h') E,diagram_equivalence_preserves_data χ χ' τ τ' h h' E⟩

end
end TYSemigroups.TYChannels.Realization
