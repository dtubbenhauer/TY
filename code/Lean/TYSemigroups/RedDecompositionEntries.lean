import TYSemigroups.Examples.OrderTwoPowerDecompositions
import Mathlib.CategoryTheory.Conj

/-! # Conjugating diagrams by the red-power decompositions

A matrix in the additive envelope takes its source index first. In the
Fourier block algebra the first index is the target row. The theorems below
identify the entries of these two descriptions for an arbitrary diagram.
-/

namespace TYSemigroups.Diagram.RedDecomposition
open CategoryTheory RedPath OrderTwoDecompositions
noncomputable section

/-- Taking an entry after changing from a one-summand object uses the
corresponding inclusion and projection of the comparison. -/
theorem singletonConj_entry {C : Type*} [Category C] [Preadditive C] {W : C} {X : Mat_ C}
    (e : (Mat_.embedding C).obj W ≅ X) (f : End W) (i j : X.ι) :
    (e.conj ((Mat_.embedding C).map f)) i j =
      e.inv i PUnit.unit ≫ f ≫ e.hom PUnit.unit j := by
  rw [Iso.conj_apply, Mat_.comp_apply]
  erw [Fintype.sum_subsingleton _ PUnit.unit, Mat_.comp_apply]
  erw [Fintype.sum_subsingleton _ PUnit.unit]
  rfl

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "J" => Mat_.embedding (Object D)

/-- A one-strand endomorphism is its evaluated scalar times the actual strand. -/
theorem strand_end_scalar (s : Option S) (f : Hom D (.one s) (.one s)) :
    f = rootScalar I χ τ H s f • ofRaw D (Raw.id (.one s)) := by
  let E := RedCells.rootEndEquiv I χ τ H s
  obtain ⟨c, rfl⟩ := E.symm.surjective (show End (Object.mk (R := D) (.one s)) from f)
  rw [RedCells.rootEndEquiv_symm_apply]
  simp

include H in
/-- For different labels every diagram between the one-strand boundaries vanishes. -/
theorem strand_hom_eq_zero {s t : Option S} (h : s ≠ t) (f : Hom D (.one s) (.one t)) :
    f = 0 := by
  apply (fixedTreeBasis I χ τ H (.one s) (.one t)).repr.injective
  ext ⟨r,p,q⟩
  change FusionProjection I (.of s) r at p
  change FusionProjection I (.of t) r at q
  cases p
  cases q
  exact (h rfl).elim

/-- For odd red powers, conjugation by the explicit fusion/splitting matrices
gives the `(target,source)` entry of the existing block equivalence. -/
theorem oddConj_entry (r : ℕ) {K : Type} [Fintype K] (b : K ≃ (Fin r → A))
    (f : End (Object.mk (R := D) (oddWord r))) (i j : K) :
    ((oddSumIso D r b).conj ((J).map f)) i j =
      RedBlocks.oddEquiv I χ τ H r f (b j) (b i) • ofRaw D (Raw.id (.one none)) := by
  rw [singletonConj_entry, RedBlocks.oddEquiv_entry]
  change compQ D _ (compQ D f _) = _
  rw [← compQ_assoc]
  exact strand_end_scalar I χ H none _

private theorem even_tree_entry (r : ℕ) (f : End (Object.mk (R := D) (evenWord r)))
    (s t : A) (h : t = s) (a c : Fin r → A) :
    castQ (R := D) rfl (congrArg (fun x => Word.one (some (I.incl x))) h)
      (compQ D (compQ D ((fixedComb D).J (evenIndexEquiv D r s a)) f)
        ((fixedComb D).P (evenIndexEquiv D r t c))) =
        RedBlocks.evenEquiv I χ τ H r f s c a • ofRaw D (Raw.id (.one (some (I.incl s)))) := by
  cases h
  rw [RedBlocks.evenEquiv_entry]
  exact strand_end_scalar I χ H _ _

/-- The even conjugated matrix has precisely the existing block at each final
root. The cast identifies the two copies of the same one-strand boundary. -/
theorem evenConj_entry (r : ℕ) {K : Type} [Fintype K] (b : K ≃ A × (Fin r → A))
    (f : End (Object.mk (R := D) (evenWord r))) (i j : K) (h : (b j).1 = (b i).1) :
    castQ (R := D) rfl (congrArg (fun x => Word.one (some (I.incl x))) h)
      (((evenSumIso D r b).conj ((J).map f)) i j) =
      RedBlocks.evenEquiv I χ τ H r f (b i).1 (b j).2 (b i).2 •
        ofRaw D (Raw.id (.one (some (I.incl (b i).1)))) := by
  rw [singletonConj_entry]
  change castQ _ _ (compQ D _ (compQ D f _)) = _
  rw [← compQ_assoc]
  exact even_tree_entry I χ H r f _ _ h _ _

include H in
/-- Every entry between different final roots vanishes in the presented category. -/
theorem evenConj_off (r : ℕ) {K : Type} [Fintype K] (b : K ≃ A × (Fin r → A))
    (f : End (Object.mk (R := D) (evenWord r))) (i j : K) (h : (b i).1 ≠ (b j).1) :
    ((evenSumIso D r b).conj ((J).map f)) i j = 0 := by
  apply strand_hom_eq_zero I χ H
  exact fun he => h (I.incl_injective (Option.some.inj he))

end
end TYSemigroups.Diagram.RedDecomposition
