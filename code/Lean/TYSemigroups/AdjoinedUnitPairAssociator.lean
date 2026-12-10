import TYSemigroups.AdjoinedUnitMonoidal
import TYSemigroups.AdjoinedUnitAssociator

/-! # Reassociation on the two factors of the unit extension

The source and target are the independently specified pair tensors.
Left and right charts only regroup copy indices. The map between the
charts uses the old TY matrix on old triples and coefficient one on
every admissible triple containing the new unit.
-/

open CategoryTheory
namespace TYSemigroups.AdjoinedUnit
open Diagram
open scoped AdjoinedUnit

universe u v
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]
private abbrev Families := ChannelFamily.{u} (Option (WithOne A)) k
private abbrev Pairs := ChannelFamily.{u} PUnit.{u+1} k × ChannelFamily.{u} (Option A) k
local notation "J" => ideal A
local notation "F" => split A k

/-- Apply each of two isomorphisms in its own tensor factor, on all four blocks. -/
noncomputable def pairTensorIso {P Q P' Q' : Pairs (A := A) (k := k)}
    (p : P ≅ P') (q : Q ≅ Q') : pairTensor P Q ≅ pairTensor P' Q' where
  hom := pairTensorMap p.hom q.hom
  inv := pairTensorMap p.inv q.inv
  hom_inv_id := by rw [← pairTensorMap_comp, p.hom_inv_id, q.hom_inv_id, pairTensorMap_id]
  inv_hom_id := by rw [← pairTensorMap_comp, p.inv_hom_id, q.inv_hom_id, pairTensorMap_id]

/-- Reindex the left bracketing of a triple in the four-block tensor. -/
noncomputable def splitLeftChart (X Y Z : Families (A := A) (k := k)) :
    pairTensor (pairTensor ((F).obj X) ((F).obj Y)) ((F).obj Z) ≅
      (F).obj (familyTensor J (familyTensor J X Y) Z) :=
  pairTensorIso (splitTensorIso X Y) (Iso.refl _) ≪≫ splitTensorIso _ _

/-- Reindex the right bracketing, keeping all exterior copy indices. -/
noncomputable def splitRightChart (X Y Z : Families (A := A) (k := k)) :
    pairTensor ((F).obj X) (pairTensor ((F).obj Y) ((F).obj Z)) ≅
      (F).obj (familyTensor J X (familyTensor J Y Z)) :=
  pairTensorIso (Iso.refl _) (splitTensorIso Y Z) ≪≫ splitTensorIso _ _

variable (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)

private noncomputable def pairReassociateAt (P Q R : Pairs (A := A) (k := k))
    (X Y Z : Families (A := A) (k := k)) (px : (F).obj X = P) (qy : (F).obj Y = Q) (rz : (F).obj Z = R) :
    pairTensor (pairTensor P Q) R ⟶ pairTensor P (pairTensor Q R) :=
  eqToHom (by rw [px, qy, rz]) ≫ (splitLeftChart X Y Z).hom ≫
    (F).map (extensionAssociatorMap χ H X Y Z) ≫ (splitRightChart X Y Z).inv ≫
    eqToHom (by rw [px, qy, rz])

/-- The prescribed associator on arbitrary pairs, including mixed direct sums.
Restoring a pair only relabels its degrees. The same multiplicity index is
kept at each leaf. The sole nontrivial coefficients come from the original TY
category through `extensionAssociatorMap`. -/
noncomputable def pairExtensionAssociatorMap (P Q R : Pairs (A := A) (k := k)) :
    pairTensor (pairTensor P Q) R ⟶ pairTensor P (pairTensor Q R) :=
  pairReassociateAt χ H P Q R (restorePair P) (restorePair Q) (restorePair R)
    (split_restorePair P) (split_restorePair Q) (split_restorePair R)

/-- At a split triple the independent pair map is computed in the original
copy indices, in both bracketings. -/
theorem pairExtensionAssociator_onSplit (X Y Z : Families (A := A) (k := k)) :
    pairExtensionAssociatorMap χ H ((F).obj X) ((F).obj Y) ((F).obj Z) =
      (splitLeftChart X Y Z).hom ≫ (F).map (extensionAssociatorMap χ H X Y Z) ≫
        (splitRightChart X Y Z).inv := by
  have h (X' Y' Z' : Families (A := A) (k := k))
      (px : (F).obj X' = (F).obj X) (qy : (F).obj Y' = (F).obj Y)
      (rz : (F).obj Z' = (F).obj Z) (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) :
      pairReassociateAt χ H ((F).obj X) ((F).obj Y) ((F).obj Z) X' Y' Z' px qy rz =
      (splitLeftChart X Y Z).hom ≫ (F).map (extensionAssociatorMap χ H X Y Z) ≫
        (splitRightChart X Y Z).inv := by
    subst X' Y' Z'
    simp only [pairReassociateAt, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h _ _ _ _ _ _ (restorePair_split X) (restorePair_split Y) (restorePair_split Z)

/-- The two binary charts intertwine the associator given independently
on pairs with the existing ambient evaluation associator, on arbitrary triples. -/
theorem pairExtensionAssociator_square (X Y Z : Families (A := A) (k := k)) :
    pairExtensionAssociatorMap χ H ((F).obj X) ((F).obj Y) ((F).obj Z) ≫
      (splitRightChart X Y Z).hom =
    (splitLeftChart X Y Z).hom ≫ (F).map (familyAssociator J χ H X Y Z).hom := by
  rw [pairExtensionAssociator_onSplit, extensionAssociator_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Equality with the associator of the strong monoidal equivalence on every
pair of summands in each of its three arguments. -/
theorem pairAssociator_eq_prescribed (P Q R : Pairs (A := A) (k := k)) :
    letI := pairMonoidalCategory χ H
    (MonoidalCategory.associator P Q R).hom = pairExtensionAssociatorMap χ H P Q R := by
  letI := familyMonoidalCategory J χ H
  letI := pairMonoidalCategory χ H
  letI := splitMonoidal χ H
  obtain ⟨X,rfl⟩ := split_obj_surjective P
  obtain ⟨Y,rfl⟩ := split_obj_surjective Q
  obtain ⟨Z,rfl⟩ := split_obj_surjective R
  apply (cancel_mono (splitRightChart X Y Z).hom).mp
  rw [pairExtensionAssociator_square]
  have h := Functor.LaxMonoidal.associativity F X Y Z
  simp only [split_tensor_map χ H] at h
  simpa only [splitLeftChart, splitRightChart, Iso.trans_hom, pairTensorIso,
    Iso.refl_hom, Category.assoc] using h.symm

local notation "D₀" => globalRelations (GroupIdeal.whole A) χ τ
local notation "L" => oldDiagramPresentation χ H

/-- The associator on actual Vec × old diagrams. On a mixed finite direct
sum the outer maps merely evaluate the old-diagram coordinates, and the
middle map is precisely the independently specified extension matrix. -/
theorem vecPlusTY_associator_eq_prescribed
    (X Y Z : ChannelFamily.{u} PUnit.{u+1} k × Mat_ (ErasedWord.Object D₀)) :
    letI := vecPlusTYCategory χ H
    (MonoidalCategory.associator X Y Z).hom = (L).functor.map
      ((pairTensorMap ((L).unitInv.app (pairTensor ((L).inverse.obj X) ((L).inverse.obj Y)))
        (𝟙 ((L).inverse.obj Z)) ≫
        pairExtensionAssociatorMap χ H ((L).inverse.obj X) ((L).inverse.obj Y) ((L).inverse.obj Z)) ≫
        pairTensorMap (𝟙 ((L).inverse.obj X))
          ((L).unit.app (pairTensor ((L).inverse.obj Y) ((L).inverse.obj Z)))) := by
  letI := pairMonoidalCategory χ H
  letI := vecPlusTYCategory χ H
  rw [vecPlusTY_associator_map χ H, pairAssociator_eq_prescribed χ H]
  rfl

end TYSemigroups.AdjoinedUnit
