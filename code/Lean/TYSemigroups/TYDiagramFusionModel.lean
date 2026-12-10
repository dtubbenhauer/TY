import TYSemigroups.ReducedSimpleLabels
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.LocalSimpleResolution
import TYSemigroups.ErasedMonoidalLinear
import TYSemigroups.TYDataExistence

/-! # The local model realizing the finite TY fusion rules (Theorem 4E.10)
Its tensor unit is the erased identity strand. Every map in the fusion
isomorphisms comes from an inclusion or projection in the diagram quotient. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.DiagramModel
open Diagram Diagram.ErasedWord
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "B" => simpleSum J χ (τ:=τ)
local instance : MonoidalCategory C := additiveMonoidalCategory J χ hn.out

theorem unit_strand : B (some 1) = 𝟙_ C := by
  change (Mat_.embedding (ErasedWord.Object D)).obj ⟨strand (some 1)⟩ =
    (Mat_.embedding (ErasedWord.Object D)).obj ⟨[]⟩
  rw [strand_unit]

theorem strand_id_nonzero (a : Option A) : 𝟙 (B a) ≠ 0 := by
  intro h
  have e := congrArg (fun f : B a ⟶ B a => f PUnit.unit PUnit.unit) h
  change (𝟙 (B a)) PUnit.unit PUnit.unit = 0 at e
  rw [Mat_.id_apply_self] at e
  change ofRaw D (Raw.id (rep (strand a))) = 0 at e
  rw [rep_strand] at e
  exact strand_identity_ne_zero J χ τ hn.out a e

theorem strand_labels {a b : Option A} (e : B a ≅ B b) : a=b := by
  by_contra h
  have hz := simpleSum_other_zero χ hn.out h e.hom
  exact strand_id_nonzero χ a (by simpa [hz] using e.hom_inv_id.symm)

theorem strand_simple (a : Option A) : Simple (B a) :=
  (simple_iff_unique_strand J χ hn.out _).mpr ⟨a,⟨Iso.refl _⟩,fun _ ⟨e⟩ => (strand_labels χ e).symm⟩

private def uniqueVertex (x y : Option A) (o : outputs J x y) (h : ∀ p : outputs J x y, p=o) :
    B x ⊗ B y ≅ B o.val where
  hom := simpleFusionP J χ x y o
  inv := simpleFusionI J χ x y o
  inv_hom_id := simpleFusion_cancel J χ x y o
  hom_inv_id := by
    letI : Subsingleton (outputs J x y) := ⟨fun a b => (h a).trans (h b).symm⟩
    simpa only [Fintype.sum_subsingleton _ o] using simpleFusion_complete J χ (τ:=τ) x y

def blackBlack (a b : A) : B (some a) ⊗ B (some b) ≅ B (some (a*b)) :=
  uniqueVertex χ (some a) (some b) ⟨_,by classical simp [outputs,FusionRules.simple]⟩
    (fun ⟨_,h⟩ => Subtype.ext (by simpa [outputs,FusionRules.simple] using h))

def blackRed (a : A) : B (some a) ⊗ B none ≅ B none :=
  uniqueVertex χ (some a) none ⟨_,by classical simp [outputs,FusionRules.simple]⟩
    (fun ⟨_,h⟩ => Subtype.ext (by simpa [outputs,FusionRules.simple] using h))

def redBlack (a : A) : B none ⊗ B (some a) ≅ B none :=
  uniqueVertex χ none (some a) ⟨_,by classical simp [outputs,FusionRules.simple]⟩
    (fun ⟨_,h⟩ => Subtype.ext (by simpa [outputs,FusionRules.simple] using h))

private def redSquareFin : B none ⊗ B none ≅ ⨁ fun i : Fin (Fintype.card A) =>
    B (some ((Fintype.equivFin A).symm i)) := by
  classical
  let e := (Fintype.equivFin A).symm
  let X (i : Fin (Fintype.card A)) := B (some (e i))
  let p (i : Fin (Fintype.card A)) : B none ⊗ B none ⟶ X i :=
    simpleFusionP J χ none none (ThreeRedTrees.redChannels (e i))
  let v (i : Fin (Fintype.card A)) : X i ⟶ B none ⊗ B none :=
    simpleFusionI J χ none none (ThreeRedTrees.redChannels (e i))
  refine ⟨biproduct.lift p,biproduct.desc v,?_,?_⟩
  · rw [biproduct.lift_desc]
    have h := simpleFusion_complete J χ (τ:=τ) none none
    rw [← (ThreeRedTrees.redChannels (I:=J)).sum_comp, ← e.sum_comp] at h
    exact h
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [biproduct.ι_desc_assoc,Category.id_comp,Category.assoc,biproduct.lift_π]
    by_cases h : i=j
    · subst j
      rw [biproduct.ι_π_self]
      exact simpleFusion_cancel J χ none none _
    · rw [biproduct.ι_π_ne X h]
      exact simpleSum_other_zero χ hn.out (fun ij => h (e.injective (Option.some.inj ij))) _

/-- The direct sum is indexed by the original group, in any universe. -/
def redSquare : B none ⊗ B none ≅ ⨁ (fun a : A => B (some a)) :=
  redSquareFin χ ≪≫ biproduct.whiskerEquiv (g:=fun a : A => B (some a)) (Fintype.equivFin A).symm (fun _ => Iso.refl _)

/-- Morphisms between arbitrary diagram sums are finite-dimensional. -/
theorem finiteHom (X Y : C) : FiniteDimensional k (X ⟶ Y) := by
  let F := (evaluationEquivalence J χ τ hn.out).functor
  letI : F.Additive := inferInstanceAs ((evaluationEquivalence J χ τ hn.out).functor.Additive)
  letI : F.Linear k := inferInstanceAs ((evaluationEquivalence J χ τ hn.out).functor.Linear k)
  letI : FiniteDimensional k (F.obj X ⟶ F.obj Y) :=
    inferInstanceAs (FiniteDimensional k (∀ a : Option A,
      ((F.obj X).index a → k) →ₗ[k] ((F.obj Y).index a → k)))
  exact Module.Finite.of_injective (F.mapLinearMap k) F.map_injective

end
end TYSemigroups.TYChannels.DiagramModel
