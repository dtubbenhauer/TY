import TYSemigroups.AppendContractCoherence
import TYSemigroups.InduceJuxtaposition
import TYSemigroups.ErasedUnitLaws

/-! # Tensor product on reduced monoid words

Use list concatenation on objects and juxtaposition with boundary contractions
on diagrams. Unit labels disappear at the boundary while the diagram maps
retain their trivalent representatives. The representative functor is strong
monoidal with the explicit insertion/contraction comparison.
-/

namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory CategoryTheory.MonoidalCategory
variable {A M k : Type*} [CommGroup A] [Monoid M] [Fintype A] [Field k] [Fintype M]
    (I : GroupIdeal A M) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
def concat (U V : Object D) : Object D := ⟨U.word ++ V.word⟩
def emptyObject : Object D := ⟨[]⟩

private noncomputable def concatMap {U V X Y : Object D} (f : U ⟶ X) (g : V ⟶ Y) :
    concat I χ U V ⟶ concat I χ X Y :=
  tensorHom D (U := U.word) (X := V.word) (V := X.word) (Y := Y.word) f g

omit [Fintype M] in
private theorem concat_natural {U V X Y : Object D} (f : U ⟶ X) (g : V ⟶ Y) :
    (appendContract D U.word V.word).hom ≫ (toPositive D).map (concatMap I χ f g) =
    tensorQ D ((toPositive D).map f) ((toPositive D).map g) ≫ (appendContract D X.word Y.word).hom := by
  change _ ≫ (appendContract D U.word V.word).inv ≫ _ = _
  simp
  rfl

/-- The tensor is the diagram juxtaposition on concatenated reduced boundaries,
and its unit is the actual empty list. -/
noncomputable def monoidal : MonoidalCategory (Object D) := by
  letI := positiveMonoidal I χ hτ
  exact juxtapositionMonoidalCategory (toPositive D) (concat I χ) (concatMap I χ)
    (emptyObject I χ) (Iso.refl _) (fun U V => appendContract D U.word V.word) (concat_natural I χ)

/-- The strong tensor comparison of the representative functor contracts the
global-unit strand precisely at an empty boundary. -/
noncomputable def representativeCoreMonoidal :
    letI := positiveMonoidal I χ hτ
    letI := monoidal I χ hτ
    (toPositive D).CoreMonoidal := by
  letI := positiveMonoidal I χ hτ
  letI := juxtapositionStruct (toPositive D) (concat I χ) (concatMap I χ) (emptyObject I χ)
    (Iso.refl _) (fun U V => appendContract D U.word V.word)
  exact Monoidal.fromInducedCoreMonoidal (toPositive D)
    (juxtapositionData (toPositive D) (concat I χ) (concatMap I χ) (emptyObject I χ)
      (Iso.refl _) (fun U V => appendContract D U.word V.word) (concat_natural I χ))

/-- In the reduced category the associator is ordinary list reassociation,
including the cases involving an empty word. -/
theorem monoidal_associator (X Y Z : Object D) :
    letI := monoidal I χ hτ
    (α_ X Y Z).hom = eqToHom (congrArg (Object.mk (R := D))
      (List.append_assoc X.word Y.word Z.word)) := by
  letI := positiveMonoidal I χ hτ
  letI := monoidal I χ hτ
  let F := toPositive D
  let C := representativeCoreMonoidal I χ hτ
  apply F.map_injective
  apply (cancel_epi (C.μIso (X ⊗ Y) Z).hom).mp
  apply (cancel_epi ((C.μIso X Y).hom ▷ F.obj Z)).mp
  exact (C.associativity X Y Z).trans (appendContract_assoc I χ hτ X.word Y.word Z.word).symm

/-- The left unitor of a reduced word is the identity of its list. -/
theorem monoidal_leftUnitor (X : Object D) :
    letI := monoidal I χ hτ
    (λ_ X).hom = eqToHom (show Object.mk (R := D) ([] ++ X.word) = X from rfl) := by
  letI := positiveMonoidal I χ hτ
  letI := monoidal I χ hτ
  let F := toPositive D
  let C := representativeCoreMonoidal I χ hτ
  apply F.map_injective
  apply (cancel_epi (C.μIso (𝟙_ _) X).hom).mp
  apply (cancel_epi (C.εIso.hom ▷ F.obj X)).mp
  refine (C.left_unitality X).symm.trans ?_
  change (λ_ (F.obj X)).hom = (𝟙 (𝟙_ (Diagram.Object D)) ▷ F.obj X) ≫
    (λ_ (F.obj X)).hom ≫ F.map (eqToHom rfl)
  simp

/-- The right unitor of a reduced word is the canonical cast for append-nil. -/
theorem monoidal_rightUnitor (X : Object D) :
    letI := monoidal I χ hτ
    (ρ_ X).hom = eqToHom (congrArg (Object.mk (R := D)) (List.append_nil X.word)) := by
  letI := positiveMonoidal I χ hτ
  letI := monoidal I χ hτ
  let F := toPositive D
  let C := representativeCoreMonoidal I χ hτ
  apply F.map_injective
  apply (cancel_epi (C.μIso X (𝟙_ _)).hom).mp
  apply (cancel_epi (F.obj X ◁ C.εIso.hom)).mp
  refine (C.right_unitality X).symm.trans ?_
  change (ρ_ (F.obj X)).hom = (F.obj X ◁ 𝟙 (𝟙_ (Diagram.Object D))) ≫
    (appendContract D X.word []).hom ≫ F.map (eqToHom _)
  rw [eqToHom_map, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (appendContract_nil_hom I χ (τ := τ) X.word).symm

end TYSemigroups.Diagram.ErasedWord
