import TYSemigroups.BlackWordRealization
import TYSemigroups.BlackReducedPresentation
import TYSemigroups.ErasedMonoidal

/-! # The black subcalculus on genuinely reduced monoid boundaries (5D.6)

A word of nonunit black labels is sent to precisely the same word of black
strands. The empty source is sent to the empty diagram boundary; the distinct
local identity is kept whenever it is a nonunit. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.BlackStrands
open BlackGraded BlackPresentation Semigroupal
noncomputable section
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "ω" => (1 : S → S → S → kˣ)
local notation "hω" => trivialCocycle (S := S) (k := k)
local notation "C" => Reduced.Object ω hω
local notation "K" => ErasedWord.positiveEquivalence D
local notation "F" => Reduced.evaluation ω hω ⋙ lineFunctor I χ (τ := τ)
local notation "G" => F ⋙ CategoryTheory.Equivalence.inverse K

theorem trivialNormalized : BlackCocycle.Normalized ω := ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩

def nonunitLetter (s : Reduced.Letter S) : ErasedLetter S :=
  ⟨some s.val, fun h => s.property (Option.some.inj h)⟩

def erasedBoundary (U : C) : ErasedWord.Object D := ⟨U.map nonunitLetter⟩

theorem rep_erasedBoundary (U : C) :
    (onBoundary I χ (τ:=τ) (Reduced.representative ω hω U)).word =
      ErasedWord.rep (erasedBoundary I χ (τ:=τ) U).word := by
  change boundary (Reduced.rep U) = ErasedWord.rep (U.map nonunitLetter)
  cases U with
  | nil => rfl
  | cons a l => simp [boundary,Reduced.rep,nonunitLetter,ErasedWord.rep,List.map_map,Function.comp_def]

private def realizeErased (U : C) : (F).obj U ≅ (K).functor.obj (erasedBoundary I χ (τ:=τ) U) :=
  expandBoundary I χ (Reduced.representative ω hω U) ≪≫
    eqToIso (congrArg (Object.mk (R:=D)) (rep_erasedBoundary I χ U))

private def comparisonObj (U : C) : (G).obj U ≅ erasedBoundary I χ (τ:=τ) U := (K).functor.preimageIso
  ((K).counitIso.app ((F).obj U) ≪≫ realizeErased I χ U)

def reducedInclusion : C ⥤ ErasedWord.Object D :=
  (G).copyObj (erasedBoundary I χ) (comparisonObj I χ)

@[simp] theorem reducedInclusion_obj (U : C) :
    ((reducedInclusion I χ (τ:=τ)).obj U).word = U.map nonunitLetter := rfl

@[simp] theorem reducedInclusion_empty :
    (reducedInclusion I χ (τ:=τ)).obj (Reduced.empty ω hω) = (⟨[]⟩ : ErasedWord.Object D) := rfl

theorem reducedInclusion_nonunit (s : S) (hs : s ≠ 1) :
    ((reducedInclusion I χ (τ:=τ)).obj (Reduced.strand s)).word = [⟨some s, fun h => hs (Option.some.inj h)⟩] := by
  classical
  simp [reducedInclusion_obj,Reduced.strand,hs,nonunitLetter]

/-- On every reduced Hom, the map is exactly the positive word inclusion
between the canonical representative words, with endpoint casts. -/
theorem reducedInclusion_map (U V : C) (f : U ⟶ V) :
    (ErasedWord.toPositive D).map ((reducedInclusion I χ (τ:=τ)).map f) =
      eqToHom (congrArg (Object.mk (R:=D)) (rep_erasedBoundary I χ U).symm) ≫
      (wordInclusion I χ).map (X := Reduced.representative ω hω U) (Y := Reduced.representative ω hω V) f ≫
      eqToHom (congrArg (Object.mk (R:=D)) (rep_erasedBoundary I χ V)) := by
  let ξ := (K).counitIso
  have nat := ξ.hom.naturality ((F).map f)
  change (K).functor.map ((comparisonObj I χ U).inv ≫ (G).map f ≫ (comparisonObj I χ V).hom) = _
  simp only [Functor.map_comp,comparisonObj,Functor.preimageIso_inv,Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_inv,Iso.trans_hom, Category.assoc]
  change (realizeErased I χ U).inv ≫ ξ.inv.app _ ≫
      ((K).inverse ⋙ (K).functor).map ((F).map f) ≫ ξ.hom.app _ ≫ (realizeErased I χ V).hom = _
  erw [reassoc_of% nat, Iso.inv_hom_id_app_assoc]
  simp only [Functor.id_map, realizeErased, Iso.trans_inv, Iso.trans_hom, eqToIso.hom,
    eqToIso.inv, wordInclusion, Functor.copyObj, Category.assoc]
  rfl

instance reducedAdditive : (reducedInclusion I χ (τ:=τ)).Additive where
  map_add {U V} f g := by
    change (ErasedWord.toPositive D).map ((reducedInclusion I χ).map (f+g)) =
      (ErasedWord.toPositive D).map ((reducedInclusion I χ).map f) +
        (ErasedWord.toPositive D).map ((reducedInclusion I χ).map g)
    simp only [reducedInclusion_map]
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

instance reducedLinear : (reducedInclusion I χ (τ:=τ)).Linear k where
  map_smul {U V} f c := by
    change (ErasedWord.toPositive D).map ((reducedInclusion I χ).map (c • f)) =
      c • (ErasedWord.toPositive D).map ((reducedInclusion I χ).map f)
    simp only [reducedInclusion_map]
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

variable [Fintype S] (H : (Fintype.card A : k)*τ^2=1)
include H in
theorem reducedInclusion_fullyFaithful :
    (reducedInclusion I χ (τ:=τ)).Full ∧ (reducedInclusion I χ (τ:=τ)).Faithful := by
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨H⟩
  exact ⟨Functor.Full.of_iso ((G).isoCopyObj _ _), Functor.Faithful.of_iso ((G).isoCopyObj _ _)⟩

/-- On the genuine reduced word categories the strong semigroupal comparison
extends over both unit diagrams. -/
def reducedInclusionMonoidal :
    letI := Reduced.monoidal ω hω trivialNormalized
    letI := ErasedWord.monoidal I χ H
    (reducedInclusion I χ (τ:=τ)).Monoidal := by
  letI := Reduced.monoidal ω hω trivialNormalized
  letI := ErasedWord.positiveMonoidal I χ H
  letI := ErasedWord.monoidal I χ H
  letI : (K).functor.Monoidal := (ErasedWord.representativeCoreMonoidal I χ H).toMonoidal
  let c₁ := (Reduced.wordEquivalence ω hω trivialNormalized).comparison
  let c₂ := lineComparison I χ (τ:=τ)
  let c₃ := (forgetUnitEquivalence (K)).inverseComparison
  let c : (ofMonoidal C).Comparison (ofMonoidal (ErasedWord.Object D)) (reducedInclusion I χ) :=
    ((c₁.comp c₂).comp c₃).copyObj (erasedBoundary I χ) (comparisonObj I χ)
  exact (c.withUnit (Iso.refl _)).toMonoidal

end
end TYSemigroups.Diagram.BlackStrands
