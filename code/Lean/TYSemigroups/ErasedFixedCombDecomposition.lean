import TYSemigroups.FixedCombDecomposition
import TYSemigroups.ErasedMixedAbsorption

/-! Transfer an explicit summand decomposition to the monoid diagram category.
Only the global identity is erased. The comparison uses equality of the
chosen representative on each strand and the fully faithful representative
functor on sums. -/

open CategoryTheory

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
    {I : GroupIdeal A S} {χ : TYBicharacter A k} {τ : k}
    {J : Type} [Fintype J]

local notation "D" => globalRelations I χ τ
local notation "F" => sumToPositive (I := I) (χ := χ) (τ := τ)

/-- Finite formal sum of the reduced strands. Its `j`-th word is empty
exactly when that label is the global identity. -/
noncomputable def combRootSum (R : Relations I k) (root : J → Option S) : Mat_ (Object R) where
  ι := J
  X j := ⟨strand (root j)⟩

/-- Passing to nonempty representatives restores the original root strands. -/
theorem combRootSum_toPositive (root : J → Option S) :
    Diagram.combRootSum D root = (F).obj (combRootSum D root) := by
  change (⟨J, fun j => ⟨Word.one (root j)⟩⟩ : Mat_ (Diagram.Object D)) =
    ⟨J, fun j => ⟨rep (strand (root j))⟩⟩
  simp only [rep_strand]

/-- A splitting of the positive representative induces the corresponding
splitting of the actual reduced boundary. The representative functor
identifies the two diagrams up to the boundary equalities. -/
noncomputable def rootIsoOfRepresentative (U : ErasedWord S) {W : Word S}
    (hW : rep U = W) (root : J → Option S)
    (i : (Mat_.embedding (Diagram.Object D)).obj ⟨W⟩ ≅ Diagram.combRootSum D root) :
    (Mat_.embedding (Object D)).obj ⟨U⟩ ≅ combRootSum D root :=
  (F).preimageIso ((Mat_.embedding (Diagram.Object D)).mapIso
    (eqToIso (congrArg (pos D) hW)) ≪≫ i ≪≫ eqToIso (combRootSum_toPositive root))

/-- The image of the reduced comparison is the given decomposition on
representatives, with only the equalities of boundary words inserted. -/
theorem rootIsoOfRepresentative_map (U : ErasedWord S) {W : Word S}
    (hW : rep U = W) (root : J → Option S)
    (i : (Mat_.embedding (Diagram.Object D)).obj ⟨W⟩ ≅ Diagram.combRootSum D root) :
    (F).mapIso (rootIsoOfRepresentative U hW root i) =
      (Mat_.embedding (Diagram.Object D)).mapIso (eqToIso (congrArg (pos D) hW)) ≪≫
        i ≪≫ eqToIso (combRootSum_toPositive root) := by
  apply Iso.ext
  exact (F).map_preimage _

/-- Apply a positive-power splitting to the actual reduced red boundary. -/
noncomputable def redPowerRootIso (n : ℕ) (hn : 0 < n) (root : J → Option S)
    (i : (Mat_.embedding (Diagram.Object D)).obj ⟨Word.redPower n hn⟩ ≅ Diagram.combRootSum D root) :
    (Mat_.embedding (Object D)).obj ⟨redPower S n⟩ ≅ combRootSum D root :=
  rootIsoOfRepresentative _ (rep_redPower n hn) root i

local notation "L" => Mat_.embedding (Diagram.Object D)

private def wordFamily (R : Relations I k) (w : J → Word S) : Mat_ (Diagram.Object R) where
  ι := J
  X j := pos R (w j)

private theorem mapToFamily {W : Word S} {x y : J → Word S} (h : x = y)
    (f : (L).obj ⟨W⟩ ⟶ wordFamily D x) (j : J) :
    (f ≫ eqToHom (congrArg (wordFamily D) h)) PUnit.unit j =
      (f PUnit.unit j : pos D W ⟶ pos D (x j)) ≫ eqToHom (congrArg (fun v => pos D (v j)) h) := by
  subst y
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem mapFromFamily {W : Word S} {x y : J → Word S} (h : x = y)
    (f : wordFamily D x ⟶ (L).obj ⟨W⟩) (j : J) :
    (eqToHom (congrArg (wordFamily D) h.symm) ≫ f) j PUnit.unit =
      eqToHom (congrArg (fun v => pos D (v j)) h.symm) ≫ (f j PUnit.unit : pos D (x j) ⟶ pos D W) := by
  subst y
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- On each target summand the forward comparison is the original fusion entry with its two boundary identifications. -/
theorem rootIsoOfRepresentative_hom_apply (U : ErasedWord S) {W : Word S}
    (hW : rep U = W) (root : J → Option S)
    (i : (L).obj ⟨W⟩ ≅ Diagram.combRootSum D root) (j : J) :
    (rootIsoOfRepresentative U hW root i).hom PUnit.unit j =
      eqToHom (congrArg (pos D) hW) ≫ (i.hom PUnit.unit j : pos D W ⟶ pos D (Word.one (root j))) ≫
        eqToHom (congrArg (pos D) (rep_strand (root j)).symm) := by
  subst W
  have z := congrArg (fun a => a.hom PUnit.unit j) (rootIsoOfRepresentative_map U rfl root i)
  rw [eqToHom_refl, Category.id_comp]
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_hom] at z
  refine z.trans ?_
  exact mapToFamily (x := fun a => Word.one (root a)) (y := fun a => rep (strand (root a)))
    (funext fun a => (rep_strand _).symm) i.hom j

/-- The inverse comparison reads the same boundary identifications in reverse order around the inclusion. -/
theorem rootIsoOfRepresentative_inv_apply (U : ErasedWord S) {W : Word S}
    (hW : rep U = W) (root : J → Option S)
    (i : (L).obj ⟨W⟩ ≅ Diagram.combRootSum D root) (j : J) :
    (rootIsoOfRepresentative U hW root i).inv j PUnit.unit =
      eqToHom (congrArg (pos D) (rep_strand (root j))) ≫
        (i.inv j PUnit.unit : pos D (Word.one (root j)) ⟶ pos D W) ≫ eqToHom (congrArg (pos D) hW.symm) := by
  subst W
  have z := congrArg (fun a => a.inv j PUnit.unit) (rootIsoOfRepresentative_map U rfl root i)
  rw [eqToHom_refl, Category.comp_id]
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_inv] at z
  refine z.trans ?_
  exact mapFromFamily (x := fun a => Word.one (root a)) (y := fun a => rep (strand (root a)))
    (funext fun a => (rep_strand _).symm) i.inv j

variable [Fintype S]

/-- Split the reduced word itself into the given enumeration of reduced root strands. -/
noncomputable def reducedFixedCombIsoOfPaths (U : ErasedWord S) (root : J → Option S)
    (path : ∀ j, (fixedComb D).Index (rep U) (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb D).Index (rep U) r))) :
    (Mat_.embedding (Object D)).obj ⟨U⟩ ≅ combRootSum D root :=
  rootIsoOfRepresentative U rfl root (fixedCombIsoOfPaths D _ root path hpath)

/-- The forward and inverse entries are the reduced fusion and splitting trees. -/
theorem reducedFixedCombIsoOfPaths_entries (U : ErasedWord S) (root : J → Option S)
    (path : ∀ j, (fixedComb D).Index (rep U) (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb D).Index (rep U) r))) (j : J) :
    (reducedFixedCombIsoOfPaths U root path hpath).hom PUnit.unit j =
      rootProjection I χ τ U (root j) (path j) ∧
    (reducedFixedCombIsoOfPaths U root path hpath).inv j PUnit.unit =
      rootInclusion I χ τ U (root j) (path j) := by
  constructor
  · unfold reducedFixedCombIsoOfPaths rootProjection
    rw [rootIsoOfRepresentative_hom_apply, eqToHom_refl, Category.id_comp]
    rfl
  · unfold reducedFixedCombIsoOfPaths rootInclusion
    rw [rootIsoOfRepresentative_inv_apply, eqToHom_refl, Category.comp_id]
    rfl
end TYSemigroups.Diagram.ErasedWord
