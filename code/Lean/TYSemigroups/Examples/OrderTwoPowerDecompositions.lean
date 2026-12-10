import TYSemigroups.FixedCombDecomposition
import TYSemigroups.RedCellProjectors
import TYSemigroups.OrderTwoChannels
import Mathlib.Tactic.FinCases

/-! # The three object decompositions of Example 6E.4

The summands are numbered with the identity of the ideal first. For four red
strands the final root is ordered first, then the two-strand prefix. For five
strands the two-strand prefix is ordered first, then the four-strand prefix.
All the comparison maps are morphisms of the additive diagram category.
-/

namespace TYSemigroups.Diagram.OrderTwoDecompositions
open CategoryTheory CategoryTheory.Limits RedPath
noncomputable section

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    {I : GroupIdeal A S} {χ : TYBicharacter A k}
    (T : OrderTwoData χ)

private def labelEquiv : Fin 2 ≃ A := by
  classical
  refine Equiv.ofBijective ![1, T.g] ⟨?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (T.ne_one h).elim | exact (T.ne_one h.symm).elim
  · intro a
    rcases T.cases a with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private def fourPairs : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := ![(0,0), (0,1), (1,0), (1,1)]
  invFun := fun p => ![![0,1], ![2,3]] p.1 p.2
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> rfl

private def onePrefix : A ≃ (Fin 1 → A) where
  toFun := fun a _ => a
  invFun := fun f => f 0
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i; rfl

private def twoPrefixes : A × A ≃ (Fin 2 → A) where
  toFun := fun p => ![p.1,p.2]
  invFun := fun f => (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- The odd comb has one free label at each even prefix. This enumeration
includes the root in its codomain, hence already discards every empty block. -/
def oddAllIndices (D : Relations I k) (r : ℕ) :
    (Fin r → A) ≃ (Σ s, (fixedComb D).Index (oddWord r) s) := by
  refine Equiv.ofBijective (fun a => ⟨none, oddIndexEquiv D r a⟩) ⟨?_, ?_⟩
  · intro a b h
    exact (oddIndexEquiv D r).injective (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨s,p⟩
    by_cases hs : s = none
    · subst s
      exact ⟨(oddIndexEquiv D r).symm p, congrArg (Sigma.mk none) ((oddIndexEquiv D r).apply_symm_apply p)⟩
    · exact ((odd_other_empty D r s hs).false p).elim

/-- An even comb has the final black root followed by the free earlier prefixes. -/
def evenAllIndices (D : Relations I k) (r : ℕ) :
    (A × (Fin r → A)) ≃ (Σ s, (fixedComb D).Index (evenWord r) s) := by
  refine Equiv.ofBijective (fun p => ⟨some (I.incl p.1), evenIndexEquiv D r p.1 p.2⟩) ⟨?_, ?_⟩
  · rintro ⟨t,a⟩ ⟨u,b⟩ h
    obtain rfl := I.incl_injective (Option.some.inj (congrArg Sigma.fst h))
    exact congrArg (Prod.mk t) ((evenIndexEquiv D r t).injective (eq_of_heq (Sigma.mk.inj h).2))
  · rintro ⟨s,p⟩
    by_cases hs : ∃ t : A, some (I.incl t) = s
    · obtain ⟨t,rfl⟩ := hs
      exact ⟨(t,(evenIndexEquiv D r t).symm p),
        congrArg (Sigma.mk (some (I.incl t))) ((evenIndexEquiv D r t).apply_symm_apply p)⟩
    · exact ((even_other_empty D r s hs).false p).elim

/-- Order of the components for `m³`, indexed by the root of its first pair. -/
def threePaths : Fin 2 ≃ (Fin 1 → A) := (labelEquiv T).trans onePrefix

/-- Order of the components for `m⁴`, namely (final root, earlier prefix)
equal to `(e,e), (e,g), (g,e), (g,g)`. -/
def fourPaths : Fin 4 ≃ A × (Fin 1 → A) :=
  fourPairs.trans ((labelEquiv T).prodCongr (threePaths T))

/-- Order of the components for `m⁵`, namely (two-strand prefix, four-strand
prefix) equal to `(e,e), (e,g), (g,e), (g,g)`. -/
def fivePaths : Fin 4 ≃ (Fin 2 → A) :=
  fourPairs.trans (((labelEquiv T).prodCongr (labelEquiv T)).trans twoPrefixes)

omit [Fintype A] in
theorem threePaths_labels : (threePaths T 0) 0 = 1 ∧ (threePaths T 1) 0 = T.g := ⟨rfl,rfl⟩

omit [Fintype A] in
theorem fourPaths_labels :
    (fun i => ((fourPaths T i).1, (fourPaths T i).2 0)) =
      ![(1,1), (1,T.g), (T.g,1), (T.g,T.g)] := by
  funext i; fin_cases i <;> rfl

omit [Fintype A] in
theorem fivePaths_labels :
    (fun i => ((fivePaths T i) 0, (fivePaths T i) 1)) =
      ![(1,1), (1,T.g), (T.g,1), (T.g,T.g)] := by
  funext i; fin_cases i <;> rfl

variable (D : Relations I k)

/-- A word of odd red length is the direct sum of red strands indexed by any
numbering of its prefix paths. Over a nonunital semigroup this is an isomorphism
in the additive envelope of the nonempty-word presentation. -/
def oddSumIso (r : ℕ) {J : Type} [Fintype J] (b : J ≃ (Fin r → A)) :
    (Mat_.embedding (Object D)).obj ⟨oddWord r⟩ ≅
      combRootSum D (fun _ : J => none) :=
  fixedCombIsoOfPaths D (oddWord r) (fun _ => none)
    (fun j => oddIndexEquiv D r (b j)) (b.trans (oddAllIndices D r)).bijective

/-- For an even power the final prefix labels the black strand in each summand.
Indices with the same final root specify independent summands. -/
def evenSumIso (r : ℕ) {J : Type} [Fintype J] (b : J ≃ A × (Fin r → A)) :
    (Mat_.embedding (Object D)).obj ⟨evenWord r⟩ ≅
      combRootSum D (fun j => some (I.incl (b j).1)) :=
  fixedCombIsoOfPaths D (evenWord r) (fun j => some (I.incl (b j).1))
    (fun j => evenIndexEquiv D r (b j).1 (b j).2) (b.trans (evenAllIndices D r)).bijective

/-- The row of the odd comparison consists of the fusion trees, and its inverse
column consists of the splitting trees with exactly the same prefix labels. -/
theorem oddSumIso_components (r : ℕ) {J : Type} [Fintype J] (b : J ≃ (Fin r → A)) (j : J) :
    (oddSumIso D r b).hom PUnit.unit j = (fixedComb D).P (oddIndexEquiv D r (b j)) ∧
    (oddSumIso D r b).inv j PUnit.unit = (fixedComb D).J (oddIndexEquiv D r (b j)) :=
  ⟨rfl,rfl⟩

theorem evenSumIso_components (r : ℕ) {J : Type} [Fintype J] (b : J ≃ A × (Fin r → A)) (j : J) :
    (evenSumIso D r b).hom PUnit.unit j = (fixedComb D).P (evenIndexEquiv D r (b j).1 (b j).2) ∧
    (evenSumIso D r b).inv j PUnit.unit = (fixedComb D).J (evenIndexEquiv D r (b j).1 (b j).2) :=
  ⟨rfl,rfl⟩

/-- Example 6E.4, three red strands split as two red summands. -/
def threeRedIso :
    (Mat_.embedding (Object D)).obj ⟨Word.redPower 3 (by decide)⟩ ≅
      combRootSum D (fun _ : Fin 2 => none) :=
  oddSumIso D 1 (threePaths T)

/-- Example 6E.4, four red strands split as (e,e,g,g), using the identity
of the group ideal even when the ambient semigroup has no global identity. -/
def fourRedIso :
    (Mat_.embedding (Object D)).obj ⟨Word.redPower 4 (by decide)⟩ ≅
      combRootSum D (fun i => some (I.incl (fourPaths T i).1)) :=
  evenSumIso D 1 (fourPaths T)

/-- Example 6E.4, five red strands split as four red summands, with the two
internal labels read in the order in which the left comb meets them. -/
def fiveRedIso :
    (Mat_.embedding (Object D)).obj ⟨Word.redPower 5 (by decide)⟩ ≅
      combRootSum D (fun _ : Fin 4 => none) :=
  oddSumIso D 2 (fivePaths T)

omit [Fintype A] in
/-- The actual sequence of labels in the target of the four-red isomorphism. -/
theorem fourRedIso_roots :
    (fun i => (fourPaths T i).1) = ![1,1,T.g,T.g] := by
  funext i
  fin_cases i <;> rfl

/-- All three comparisons of Example 6E.4, in the arity order of the paper. -/
def example6E4 :
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 3 (by decide)⟩ ≅
        combRootSum D (fun _ : Fin 2 => none)) ×
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 4 (by decide)⟩ ≅
        combRootSum D (fun i => some (I.incl (fourPaths T i).1))) ×
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 5 (by decide)⟩ ≅
        combRootSum D (fun _ : Fin 4 => none)) :=
  ⟨threeRedIso T D, fourRedIso T D, fiveRedIso T D⟩

/-- The same three decompositions with mathlib's chosen biproduct as target.
Here the middle target displays the four labels literally. -/
def example6E4_biproducts :
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 3 (by decide)⟩ ≅
        ⨁ fun _ : Fin 2 => (Mat_.embedding (Object D)).obj ⟨Word.one none⟩) ×
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 4 (by decide)⟩ ≅
        ⨁ fun i : Fin 4 => (Mat_.embedding (Object D)).obj
          ⟨Word.one (some (I.incl (![1,1,T.g,T.g] i)))⟩) ×
    ((Mat_.embedding (Object D)).obj ⟨Word.redPower 5 (by decide)⟩ ≅
        ⨁ fun _ : Fin 4 => (Mat_.embedding (Object D)).obj ⟨Word.one none⟩) := by
  refine ⟨threeRedIso T D ≪≫ (combRootSum D (fun _ : Fin 2 => none)).isoBiproductEmbedding,
    ?_, fiveRedIso T D ≪≫ (combRootSum D (fun _ : Fin 4 => none)).isoBiproductEmbedding⟩
  rw [← fourRedIso_roots T]
  exact fourRedIso T D ≪≫ (combRootSum D (fun i => some (I.incl (fourPaths T i).1))).isoBiproductEmbedding

/-- Project to position `j` of the four-strand decomposition and split back into
the original word. This composite is in its actual diagram endomorphism algebra. -/
def fourSummand (j : Fin 4) : End (Object.mk (R := D) (evenWord 1)) :=
  compQ D ((fourRedIso T D).hom PUnit.unit j) ((fourRedIso T D).inv j PUnit.unit)

variable {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D₀" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

include H in
/-- The Fourier idempotents of (6C.7) recover the two groups of two summands
in the displayed decomposition, inside the four-strand diagram algebra. -/
theorem fourRedIso_centralProjectors :
    RedSites.rootProjector D₀ χ 1 1 = fourSummand T D₀ 0 + fourSummand T D₀ 1 ∧
    RedSites.rootProjector D₀ χ 1 T.g = fourSummand T D₀ 2 + fourSummand T D₀ 3 := by
  classical
  have atRoot (t : A) :
      RedSites.rootProjector D₀ χ 1 t =
      RedCells.matrixUnit I χ τ (evenWord 1) _ (evenIndexEquiv D₀ 1 t (onePrefix 1))
        (evenIndexEquiv D₀ 1 t (onePrefix 1)) +
      RedCells.matrixUnit I χ τ (evenWord 1) _ (evenIndexEquiv D₀ 1 t (onePrefix T.g))
        (evenIndexEquiv D₀ 1 t (onePrefix T.g)) := by
    let e := (onePrefix (A := A)).trans (evenIndexEquiv D₀ 1 t)
    let term := fun j => RedCells.matrixUnit I χ τ (evenWord 1) (some (I.incl t)) j j
    rw [← RedCells.rootIdempotent_even I χ τ H, RedCells.rootIdempotent]
    exact (e.sum_comp term).symm.trans (T.sum_eq_pair (fun a => term (e a)))
  exact ⟨atRoot 1, atRoot T.g⟩

end
end TYSemigroups.Diagram.OrderTwoDecompositions
