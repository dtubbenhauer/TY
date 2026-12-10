import TYSemigroups.FixedComb
import Mathlib.CategoryTheory.Preadditive.Mat

/-! A fixed comb resolves each nonempty word into one strand for every
labelled path. The two matrices in the additive diagram category are
made from the fusion and splitting trees themselves. A small finite
enumeration lets applications choose the order in which to list copies. -/

open CategoryTheory CategoryTheory.Limits

namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Field k] [Fintype A] [Fintype S]
    {I : GroupIdeal A S} (R : Relations I k) {J : Type} [Fintype J]

/-- The finite formal sum with one strand of label `root j` in position `j`. -/
def combRootSum (root : J → Option S) : Mat_ (Object R) where
  ι := J
  X j := ⟨Word.one (root j)⟩

private theorem offPath {W : Word S} {u v : Σ r, (fixedComb R).Index W r} (hne : u ≠ v) :
    compQ R ((fixedComb R).J u.2) ((fixedComb R).P v.2) = 0 := by
  obtain ⟨r, p⟩ := u
  obtain ⟨s, q⟩ := v
  by_cases h : r = s
  · subst s
    apply (fixedComb R).off
    rintro rfl
    exact hne rfl
  · exact (fixedComb R).other p q h

/-- Each labelled path gives one strand summand of the word. The point of the
bicone is the word itself in the category of presented diagrams. -/
noncomputable def fixedCombBicone (W : Word S) :
    Bicone (fun t : Σ r, (fixedComb R).Index W r => (⟨Word.one t.1⟩ : Object R)) where
  pt := ⟨W⟩
  π t := (fixedComb R).P t.2
  ι t := (fixedComb R).J t.2
  ι_π i j := by
    classical
    by_cases h : i = j
    · subst j
      rw [dif_pos rfl, eqToHom_refl]
      exact (fixedComb R).cancel i.2
    · rw [dif_neg h]
      exact offPath R h

/-- Fixed-tree cancellation and completeness give both universal properties,
already before passing to the additive envelope. -/
noncomputable def fixedCombIsBilimit (W : Word S) : (fixedCombBicone R W).IsBilimit := by
  classical
  let e := (Fintype.equivFin (Σ r, (fixedComb R).Index W r)).symm
  refine ((fixedCombBicone R W).whiskerIsBilimitIff e) ?_
  apply isBilimitOfTotal
  let pair (t : Σ r, (fixedComb R).Index W r) :=
    compQ R ((fixedComb R).P t.2) ((fixedComb R).J t.2)
  change (∑ i, pair (e i)) = ofRaw R (Raw.id W)
  rw [e.sum_comp pair, Fintype.sum_sigma]
  exact (fixedComb R).complete W

/-- The matrix from a word to the listed summands consists of the fixed
fusion trees. The inverse matrix consists of their splitting trees. -/
noncomputable def fixedCombIsoOfPaths (W : Word S) (root : J → Option S)
    (path : ∀ j, (fixedComb R).Index W (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb R).Index W r))) :
    (Mat_.embedding (Object R)).obj ⟨W⟩ ≅ combRootSum R root where
  hom _ j := (fixedComb R).P (path j)
  inv j _ := (fixedComb R).J (path j)
  hom_inv_id := by
    classical
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [Mat_.id_apply_self]
    change (∑ j : J, compQ R ((fixedComb R).P (path j)) ((fixedComb R).J (path j))) =
      ofRaw R (Raw.id W)
    let e := Equiv.ofBijective _ hpath
    let pair (t : Σ r, (fixedComb R).Index W r) :=
      compQ R ((fixedComb R).P t.2) ((fixedComb R).J t.2)
    calc
      _ = ∑ t, pair t := e.sum_comp pair
      _ = _ := by rw [Fintype.sum_sigma]; exact (fixedComb R).complete W
  inv_hom_id := by
    classical
    apply Mat_.hom_ext
    intro i j
    rw [Mat_.comp_apply]
    erw [Fintype.sum_subsingleton _ PUnit.unit]
    by_cases h : i = j
    · subst j
      rw [Mat_.id_apply_self]
      exact (fixedComb R).cancel (path i)
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      exact offPath R (hpath.injective.ne h)

@[simp] theorem fixedCombIsoOfPaths_hom_apply (W : Word S) (root : J → Option S)
    (path : ∀ j, (fixedComb R).Index W (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb R).Index W r)))
    (j : J) :
    (fixedCombIsoOfPaths R W root path hpath).hom PUnit.unit j = (fixedComb R).P (path j) := rfl

@[simp] theorem fixedCombIsoOfPaths_inv_apply (W : Word S) (root : J → Option S)
    (path : ∀ j, (fixedComb R).Index W (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb R).Index W r)))
    (j : J) :
    (fixedCombIsoOfPaths R W root path hpath).inv j PUnit.unit = (fixedComb R).J (path j) := rfl

/-- The same labelled decomposition in mathlib's chosen biproduct. -/
noncomputable def fixedCombBiproductIsoOfPaths (W : Word S) (root : J → Option S)
    (path : ∀ j, (fixedComb R).Index W (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb R).Index W r))) :
    (Mat_.embedding (Object R)).obj ⟨W⟩ ≅
      ⨁ fun j => (Mat_.embedding (Object R)).obj ⟨Word.one (root j)⟩ :=
  fixedCombIsoOfPaths R W root path hpath ≪≫ (combRootSum R root).isoBiproductEmbedding

variable (W : Word S) (root : J → Option S)
    (path : ∀ j, (fixedComb R).Index W (root j))
    (hpath : Function.Bijective (fun j => (⟨root j, path j⟩ : Σ r, (fixedComb R).Index W r)))
    (j : J)
local notation "E" => Mat_.embedding (Object R)

/-- The universal projection of the chosen biproduct recovers exactly its fusion tree. -/
@[reassoc (attr := simp)] theorem fixedCombBiproductIso_hom_π :
    (fixedCombBiproductIsoOfPaths R W root path hpath).hom ≫ biproduct.π _ j =
      (E).map (X := ⟨W⟩) (Y := ⟨Word.one (root j)⟩) ((fixedComb R).P (path j)) := by
  classical
  dsimp only [fixedCombBiproductIsoOfPaths, Iso.trans_hom]
  rw [Category.assoc, Mat_.isoBiproductEmbedding_hom]
  erw [biproduct.lift_π]
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  simp [Mat_.comp_apply, comp_dite, combRootSum]
  
/-- Including one copy and returning to the word recovers its splitting tree. -/
@[reassoc (attr := simp)] theorem fixedCombBiproductIso_ι_inv :
    biproduct.ι _ j ≫ (fixedCombBiproductIsoOfPaths R W root path hpath).inv =
      (E).map (X := ⟨Word.one (root j)⟩) (Y := ⟨W⟩) ((fixedComb R).J (path j)) := by
  classical
  dsimp only [fixedCombBiproductIsoOfPaths, Iso.trans_inv]
  rw [Mat_.isoBiproductEmbedding_inv, biproduct.ι_desc_assoc]
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  simp [Mat_.comp_apply, dite_comp, combRootSum]
end TYSemigroups.Diagram
