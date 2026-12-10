import TYSemigroups.TYClassification
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Recognition with a specified action on strands

In (4E.11) one can prescribe the map of black labels before asking whether
there is a linear monoidal equivalence. The monoidal structures on the two
directions are compatible with the unit and counit of the same equivalence.
-/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe u v w c d
variable {A : Type u} {B : Type w} {k : Type v} [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

/-- Both directions are strong monoidal, and the unit and counit of the
underlying equivalence are monoidal natural isomorphisms. -/
def HasMonoidalInverse {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (E : C ≌ D) : Prop :=
  ∃ μ : E.functor.CoreMonoidal,
    letI := μ.toMonoidal
    letI := E.inverseMonoidal
    E.IsMonoidal ∧ NatTrans.IsMonoidal E.unitIso.hom ∧ NatTrans.IsMonoidal E.counitIso.hom

theorem hasMonoidalInverse_of_core {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (E : C ≌ D) (μ : E.functor.CoreMonoidal) :
    HasMonoidalInverse E := by
  refine ⟨μ, ?_⟩
  letI := μ.toMonoidal
  letI := E.inverseMonoidal
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Recognition in an arbitrary realization. The equivalence and its inverse
are strong monoidal, and the forward functor identifies every named strand. -/
theorem recognizeFusionRulesWithInverse [Group A] (M : Realization.{c,d} A k) :
    ∃ h : ∀ a b : A, a*b = b*a,
      letI : CommGroup A := { (inferInstance : Group A) with mul_comm := h }
      ∃ (χ : TYBicharacter A k) (τ : k) (hn : (Fintype.card A : k) * τ^2 = 1)
        (E : M.C ≌ (diagram χ τ hn).C),
        E.functor.Additive ∧ E.functor.Linear k ∧ HasMonoidalInverse E ∧
        ∀ t, Nonempty (E.functor.obj (M.strand t) ≅ (diagram χ τ hn).strand t) := by
  obtain ⟨h, rest⟩ := M.recognizeFusionRules
  refine ⟨h, ?_⟩
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := h }
  obtain ⟨χ, τ, hn, ⟨μ⟩⟩ := rest
  exact ⟨χ, τ, hn, M.additiveEquivalence (diagram χ τ hn), inferInstance, inferInstance,
    hasMonoidalInverse_of_core _ μ, fun t => ⟨M.preservesStrand (diagram χ τ hn) t⟩⟩

/-- The prescribed relabelling `f` is the action on simple objects of a
linear monoidal equivalence if and only if it satisfies (4E.11).
In particular, the witnesses in the two directions use the same `f`. -/
theorem classifyDataWithRelabelling [CommGroup A] [CommGroup B]
    (χ : TYBicharacter A k) (χ' : TYBicharacter B k) (τ τ' : k)
    (hn : (Fintype.card A : k) * τ^2 = 1) (hn' : (Fintype.card B : k) * τ'^2 = 1)
    (f : A ≃* B) :
    (∃ E : (diagram χ τ hn).C ≌ (diagram χ' τ' hn').C,
      E.functor.Additive ∧ E.functor.Linear k ∧ HasMonoidalInverse E ∧
      ∀ t, Nonempty (E.functor.obj ((diagram χ τ hn).strand t) ≅
        (diagram χ' τ' hn').strand (t.map f))) ↔
      (∀ a b, χ'.value (f a) (f b) = χ.value a b) ∧ τ' = τ := by
  constructor
  · rintro ⟨E, add, lin, ⟨μ, _⟩, image⟩
    letI := add
    letI := lin
    letI := μ.toMonoidal
    let M := diagram χ τ hn
    let N := diagram χ' τ' hn'
    have induced : M.inducedGroupEquiv N E = f := by
      ext a
      exact Option.some.inj (N.labels ((M.inducedStrandIso N E (some a)).symm ≪≫
        (image (some a)).some))
    have params := diagram_equivalence_preserves_data χ χ' τ τ' hn hn' E
    rw [← induced]
    exact params
  · rintro ⟨pairing, same⟩
    subst τ'
    letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hn⟩
    letI : Fact ((Fintype.card B : k) * τ^2 = 1) := ⟨hn'⟩
    let M := diagram χ τ hn
    let N := diagram χ' τ hn'
    let μ := M.monoidalOfIsometry N χ χ' τ (DiagramModel.raw_diagram χ (τ:=τ))
      (DiagramModel.raw_diagram χ' (τ:=τ)) f pairing
    exact ⟨M.additiveEquivalence (N.reindex f), inferInstance, inferInstance,
      hasMonoidalInverse_of_core _ μ, fun t => ⟨M.preservesStrand (N.reindex f) t⟩⟩

end
end TYSemigroups.TYChannels.Realization
