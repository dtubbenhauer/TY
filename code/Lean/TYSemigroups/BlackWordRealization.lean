import TYSemigroups.BlackStrandEmbedding
import TYSemigroups.BlackWeightedComb
import TYSemigroups.BlackWeightedEquivalence
import TYSemigroups.SemigroupalCopyObj

/-! # The positive black subcalculus on literal boundaries (Proposition 5D.6)
An independently presented black word is sent to that very list of black TY
strands. A product line is identified with its word by the splitting comb.
In particular the multiplication and splitting generators have the specified
TY vertices as their images. -/
open CategoryTheory
namespace TYSemigroups.Diagram.BlackStrands
open BlackPresentation (Walk merge split)
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "η" => (1 : S → S → S → kˣ)
local notation "H" => trivialCocycle (S:=S) (k:=k)
local notation "BObj" => BlackPresentation.Weighted.Object η H
local notation "E" => BlackPresentation.Weighted.evaluation η H
local notation "L" => lineFunctor I χ (τ:=τ)
local notation "F" => E ⋙ L

def boundary (u : BlackPresentation.Word S) : Word S :=
  ⟨some u.head,u.tail.map some⟩

def onBoundary (U : BObj) : Object D := ⟨boundary U.word⟩

private def front (s t : S) : (xs : List S) →
    Object.mk (R:=D) (boundary ⟨s,t::xs⟩) ≅ Object.mk (R:=D) (boundary ⟨s*t,xs⟩)
  | [] => blackBlackIso D s t
  | x::xs => diagramTensorIso D (blackBlackIso D s t) (Iso.refl (Object.mk (R:=D) (boundary ⟨x,xs⟩)))

/-- The given left comb of multiplication projections in the target. -/
def fuseBoundary : (s : S) → (xs : List S) →
    Object.mk (R:=D) (boundary ⟨s,xs⟩) ≅ Object.mk (R:=D) (.one (some (BlackPresentation.Word.prod ⟨s,xs⟩)))
  | _, [] => Iso.refl _
  | s, t::xs => front I χ (τ:=τ) s t xs ≪≫ fuseBoundary (s*t) xs

def expandBoundary (U : BObj) : (F).obj U ≅ onBoundary I χ (τ:=τ) U :=
  (fuseBoundary I χ U.word.head U.word.tail).symm

/-- The embedding from the original black diagram quotient, with its
object action equal to the literal black boundary. -/
def wordInclusion : BObj ⥤ Object D :=
  (F).copyObj (onBoundary I χ) (expandBoundary I χ)

def wordInclusionComparison :
    (BlackPresentation.Weighted.wordCategory η H).Comparison (wordSemigroupal D) (wordInclusion I χ) :=
  ((BlackPresentation.Weighted.evaluationEquivalence η H).comparison.comp (lineComparison I χ)).copyObj
    (onBoundary I χ) (expandBoundary I χ)

instance : (wordInclusion I χ (τ:=τ)).Additive :=
  (F).additive_of_iso ((F).isoCopyObj _ _)

instance : (wordInclusion I χ (τ:=τ)).Linear k where
  map_smul := by intros; simp [wordInclusion,Functor.copyObj, Linear.comp_smul, Linear.smul_comp]

/-- Applying the inclusion to an entire multiplication comb gives the
corresponding TY comb. All its trivalent vertices occur in the same order. -/
theorem wordInclusion_fuse (U : BObj) :
    (wordInclusion I χ (τ:=τ)).map (X:=U) (Y:=⟨.one U.word.prod,rfl⟩)
      (BlackPresentation.Weighted.diagram η (BlackPresentation.Weighted.fuseWalk U.word.head U.word.tail)) =
      (fuseBoundary I χ U.word.head U.word.tail).hom := by
  let V : BObj := ⟨.one U.word.prod,rfl⟩
  have he : (E).map (X:=U) (Y:=V) (BlackPresentation.Weighted.diagram η
      (BlackPresentation.Weighted.fuseWalk U.word.head U.word.tail)) = 𝟙 ((E).obj V) := by
    apply Subtype.ext
    simp
  change (expandBoundary I χ U).inv ≫ (L).map ((E).map (X:=U) (Y:=V) _) ≫ (expandBoundary I χ V).hom = _
  rw [he,(L).map_id ((E).obj V)]
  change _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp [expandBoundary]

/-- The reflected splitting comb has exactly the inverse diagram as its image. -/
theorem wordInclusion_splitComb (U : BObj) :
    (wordInclusion I χ (τ:=τ)).map (X:=⟨.one U.word.prod,rfl⟩) (Y:=U)
      (BlackPresentation.Weighted.diagram η (BlackPresentation.Weighted.splitWalk U.word.head U.word.tail)) =
      (fuseBoundary I χ U.word.head U.word.tail).inv := by
  let V : BObj := ⟨.one U.word.prod,rfl⟩
  have he : (E).map (X:=V) (Y:=U) (BlackPresentation.Weighted.diagram η
      (BlackPresentation.Weighted.splitWalk U.word.head U.word.tail)) = 𝟙 ((E).obj U) := by
    apply Subtype.ext
    simp
  change (expandBoundary I χ V).inv ≫ (L).map ((E).map (X:=V) (Y:=U) _) ≫ (expandBoundary I χ U).hom = _
  rw [he,(L).map_id ((E).obj U)]
  change 𝟙 _ ≫ 𝟙 _ ≫ _ = _
  simp [expandBoundary]

variable [Fintype S]
theorem wordInclusion_full (hτ : (Fintype.card A : k)*τ^2 = 1) : (wordInclusion I χ (τ:=τ)).Full := by
  letI : Fact ((Fintype.card A : k)*τ^2 = 1) := ⟨hτ⟩
  exact Functor.Full.of_iso ((F).isoCopyObj _ _)

omit [Fintype S] in
theorem wordInclusion_faithful (hτ : (Fintype.card A : k)*τ^2 = 1) : (wordInclusion I χ (τ:=τ)).Faithful := by
  letI : Fact ((Fintype.card A : k)*τ^2 = 1) := ⟨hτ⟩
  exact Functor.Faithful.of_iso ((F).isoCopyObj _ _)

omit [Fintype S] in
/-- The positive black merge is the TY projection, also at a nonunit label. -/
theorem wordInclusion_merge (s t : S) :
    (wordInclusion I χ (τ:=τ)).map (X:=⟨⟨s,[t]⟩,rfl⟩) (Y:=⟨.one (s*t),rfl⟩)
      (BlackPresentation.Weighted.diagram η (merge (.first s t []))) = (blackBlackIso D s t).hom := by
  have h := wordInclusion_fuse I χ (τ:=τ) (U:=⟨⟨s,[t]⟩,rfl⟩)
  simpa only [fuseBoundary, front, Iso.trans_hom, Iso.refl_hom, Category.comp_id] using h

omit [Fintype S] in
/-- The reverse black vertex is the TY splitting inclusion. -/
theorem wordInclusion_split (s t : S) :
    (wordInclusion I χ (τ:=τ)).map (X:=⟨.one (s*t),rfl⟩) (Y:=⟨⟨s,[t]⟩,rfl⟩)
      (BlackPresentation.Weighted.diagram η (split (.first s t []))) = (blackBlackIso D s t).inv := by
  have h := wordInclusion_splitComb I χ (τ:=τ) (U:=⟨⟨s,[t]⟩,rfl⟩)
  exact h.trans (Category.id_comp (blackBlackIso D s t).inv)

/-- The actual word inclusion applied entrywise to finite sums. -/
abbrev wordSumInclusion : Mat_ BObj ⥤ Mat_ (Object D) :=
  Semigroupal.entryFunctor (wordInclusion I χ (τ:=τ))

def wordSumComparison :
    ((BlackPresentation.Weighted.wordCategory η H).onSums (BlackPresentation.Weighted.tensorBiadditive η H)).Comparison
      (additiveSemigroupal D) (wordSumInclusion I χ (τ:=τ)) :=
  (wordInclusionComparison I χ).onSums _ (diagramBiadditive I χ)

theorem wordSumFullyFaithful (hτ : (Fintype.card A : k)*τ^2 = 1) :
    (wordSumInclusion I χ (τ:=τ)).Full ∧ (wordSumInclusion I χ (τ:=τ)).Faithful := by
  letI := wordInclusion_full I χ hτ
  letI := wordInclusion_faithful I χ hτ
  exact ⟨inferInstance,inferInstance⟩

omit [Fintype S] in
/-- A sum of words lies in the same essential image as a sum of black
product strands. The forward isomorphism multiplies each summand's left comb. -/
theorem wordSumImage_iff (M : Mat_ (Object D)) :
    (wordSumInclusion I χ).essImage M ↔ (gradedFunctor I χ).essImage M := by
  constructor
  · rintro ⟨K, ⟨f⟩⟩
    let grades : BlackGraded.Space S k := ⟨K.ι, fun i => ⟨(K.X i).word.prod⟩⟩
    refine ⟨grades, ⟨?_ ≪≫ f⟩⟩
    exact permuteIso (Equiv.refl K.ι) (fun i => expandBoundary I χ (K.X i))
  · rintro ⟨grades, ⟨f⟩⟩
    let K : Mat_ BObj := ⟨grades.ι, fun i => ⟨.one (grades.X i).degree,rfl⟩⟩
    exact ⟨K, ⟨permuteIso (M:=(wordSumInclusion I χ).obj K) (N:=(gradedFunctor I χ).obj grades)
      (Equiv.refl grades.ι) (fun _ => Iso.refl _) ≪≫ f⟩⟩

omit [Fintype S] in
theorem wordSumImage_blackStrands (M : Mat_ (Object D)) :
    (wordSumInclusion I χ).essImage M ↔ ∃ (n : ℕ) (v : Fin n → S), Nonempty (blackSum I χ v ≅ M) :=
  (wordSumImage_iff I χ M).trans (mem_essImage_iff I χ M)

end
end TYSemigroups.Diagram.BlackStrands
