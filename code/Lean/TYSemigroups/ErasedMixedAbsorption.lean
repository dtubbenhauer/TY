import TYSemigroups.MixedAbsorption
import TYSemigroups.ErasedWordStatistics
import TYSemigroups.ErasedTreePairs

/-! # Absorption on reduced boundaries (Proposition 5E.3)

The target is the list of exactly `redCount U` red letters. On representatives,
the forward and inverse maps are the same trivalent diagrams as for positive
words, with the target identified by equality of words. -/

open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {S : Type*} [One S]

/-- The reduced boundary consisting of `n` red letters, including the empty
boundary at `n = 0`. -/
def redPower (S : Type*) [One S] (n : ℕ) : ErasedWord S :=
  List.replicate n ⟨none, by simp⟩

@[simp] theorem rep_redPower (n : ℕ) (h : 0 < n) :
    rep (redPower S n) = Word.redPower n h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [redPower, Word.redPower, List.replicate_succ, rep]

variable {A M k : Type*} [Group A] [Monoid M] [Fintype A] [Field k]
    {I : GroupIdeal A M} (R : Relations I k)

/-- A representative diagram gives exactly the same two maps in the reduced
category. -/
private def onReduced {U V : ErasedWord M}
    (i : Diagram.Object.mk (R := R) (rep U) ≅ ⟨rep V⟩) :
    Object.mk (R := R) U ≅ ⟨V⟩ where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

private theorem redPower_boundary (U : ErasedWord M) (h : 0 < redCount U) :
    Word.redPower (rep U).redCount (by simpa only [rep_redCount] using h) =
      rep (redPower M (redCount U)) := by
  rw [rep_redPower _ h]
  simp only [Word.redPower, rep_redCount]

/-- The diagram of Proposition 5E.3 in the reduced presentation: fuse each
black block and absorb it into its next red, or into the preceding red if
it is terminal. -/
noncomputable def mixedWordAbsorption (U : ErasedWord M) (h : 0 < redCount U) :
    Object.mk (R := R) U ≅ ⟨redPower M (redCount U)⟩ :=
  onReduced R (Diagram.mixedWordAbsorption R (rep U) (by simpa only [rep_redCount] using h) ≪≫
    eqToIso (congrArg (Diagram.Object.mk (R := R)) (redPower_boundary U h)))

/-- Splitting reverses the entire sequence of fusions on a reduced boundary. -/
theorem mixedWordAbsorption_hom_inv (U : ErasedWord M) (h : 0 < redCount U) :
    (mixedWordAbsorption R U h).hom ≫ (mixedWordAbsorption R U h).inv =
      𝟙 (Object.mk (R := R) U) := (mixedWordAbsorption R U h).hom_inv_id

theorem mixedWordAbsorption_inv_hom (U : ErasedWord M) (h : 0 < redCount U) :
    (mixedWordAbsorption R U h).inv ≫ (mixedWordAbsorption R U h).hom =
      𝟙 (Object.mk (R := R) (redPower M (redCount U))) := (mixedWordAbsorption R U h).inv_hom_id

/-- The diagrammatic normal boundary of a reduced monoid word. On a pure
black word this is the single product strand with the global unit erased. -/
noncomputable def mixedNormalForm (U : ErasedWord M) : ErasedWord M :=
  if 0 < redCount U then redPower M (redCount U) else strand (blackProduct U)

@[simp] theorem mixedNormalForm_nil :
    mixedNormalForm ([] : ErasedWord M) = [] := by simp [mixedNormalForm]

/-- Normalizing `U` uses κ at positive red count. At zero red count multiply
the pure black boundary and erase its output if the product is the global unit. -/
noncomputable def mixedNormalFormIso (U : ErasedWord M) :
    Object.mk (R := R) U ≅ ⟨mixedNormalForm U⟩ := by
  unfold mixedNormalForm
  split
  next h => exact mixedWordAbsorption R U h
  next h =>
    cases ha : blackProduct U with
    | none =>
      have h' := (Word.blackProduct_eq_none_iff (rep U)).mp ((rep_blackProduct U).trans ha)
      exact (h ((rep_redCount U) ▸ h')).elim
    | some a =>
      exact onReduced R (blackWordFusion R (rep U) a ((rep_blackProduct U).trans ha) ≪≫
        eqToIso (congrArg (Diagram.Object.mk (R := R)) (rep_strand (some a)).symm))

section Basis
variable {B : Type*} [CommGroup B] [Fintype B] [Fintype M]
    (J : GroupIdeal B M) (χ : TYBicharacter B k) (τ : k)
    (hτ : (Fintype.card B : k) * τ^2 = 1)
local notation "D" => globalRelations J χ τ

/-- Tree matrix units between the normalized boundaries, conjugated by the
chosen fusion and absorption diagrams, form a basis for every reduced Hom. -/
noncomputable def absorbedTreeBasis (U V : ErasedWord M) :
    Basis (FixedPairs J χ τ (rep (mixedNormalForm U)) (rep (mixedNormalForm V))) k (Hom D U V) :=
  (treeBasis J χ τ hτ (mixedNormalForm U) (mixedNormalForm V)).map
    (CategoryTheory.Linear.homCongr k (mixedNormalFormIso D U) (mixedNormalFormIso D V)).symm

/-- Starting at `U`, fuse or absorb, project, include, and split back to `V`. -/
@[simp] theorem absorbedTreeBasis_apply (U V : ErasedWord M)
    (p : FixedPairs J χ τ (rep (mixedNormalForm U)) (rep (mixedNormalForm V))) :
    absorbedTreeBasis J χ τ hτ U V p =
      compQ D (mixedNormalFormIso D U).hom
        (compQ D (compQ D (rootProjection J χ τ (mixedNormalForm U) p.1 p.2.1)
            (rootInclusion J χ τ (mixedNormalForm V) p.1 p.2.2))
          (mixedNormalFormIso D V).inv) := by
  rw [absorbedTreeBasis, Basis.map_apply, treeBasis_apply]
  rfl

end Basis
end TYSemigroups.Diagram.ErasedWord
