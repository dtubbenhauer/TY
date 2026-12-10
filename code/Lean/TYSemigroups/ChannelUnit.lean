import TYSemigroups.ChannelTensor

/-! The global unit in the ambient-root-graded target is the one-dimensional
family in degree `some 1`. The formulas below work for proper group ideals. -/

namespace TYSemigroups.Diagram

universe u v
open CategoryTheory

variable {A k : Type*} {S : Type u} [Group A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S)

/-- The target has one copy of the ambient identity and no other degrees. -/
noncomputable def familyUnit (S : Type u) (k : Type*) [Monoid S] [Field k] :
    ChannelFamily.{max u v} (Option S) k := by
  classical
  exact ⟨fun r => ULift.{max u v} (PLift (r = some 1))⟩

omit [Fintype S] in
@[simp] theorem outputs_global_left (x t : Option S) : t ∈ outputs I (some 1) x ↔ t = x := by
  classical
  cases x <;> simp [outputs, FusionRules.simple]

omit [Fintype S] in
@[simp] theorem outputs_global_right (x t : Option S) : t ∈ outputs I x (some 1) ↔ t = x := by
  classical
  cases x <;> simp [outputs, FusionRules.simple]

/-- Remove the forced vertex at the left end. -/
def leftUnitCopy (X : ChannelFamily.{max u v} (Option S) k) (t : Option S) :
    FusionCopies I (familyUnit.{u,v} S k).index X.index t ≃ X.index t where
  toFun c := by
    obtain ⟨x,y,⟨⟨hx⟩⟩,j,h⟩ := c
    subst x
    have h' := (outputs_global_left I y t).mp h
    exact h' ▸ j
  invFun j := ⟨some 1,t,⟨⟨rfl⟩⟩,j,(outputs_global_left I t t).mpr rfl⟩
  left_inv := by
    rintro ⟨x,y,⟨⟨hx⟩⟩,j,h⟩
    subst x
    obtain rfl := (outputs_global_left I y t).mp h
    rfl
  right_inv _ := rfl

/-- Remove the forced vertex at the right end. -/
def rightUnitCopy (X : ChannelFamily.{max u v} (Option S) k) (t : Option S) :
    FusionCopies I X.index (familyUnit.{u,v} S k).index t ≃ X.index t where
  toFun c := by
    obtain ⟨x,y,i,⟨⟨hy⟩⟩,h⟩ := c
    subst y
    have h' := (outputs_global_right I x t).mp h
    exact h' ▸ i
  invFun i := ⟨t,some 1,i,⟨⟨rfl⟩⟩,(outputs_global_right I t t).mpr rfl⟩
  left_inv := by
    rintro ⟨x,y,i,⟨⟨hy⟩⟩,h⟩
    subst y
    obtain rfl := (outputs_global_right I x t).mp h
    rfl
  right_inv _ := rfl

/-- Convert grade-by-grade reindexing of copies into an isomorphism. -/
noncomputable def reindexFamily {X Y : ChannelFamily.{max u v} (Option S) k}
    (e : ∀ t, X.index t ≃ Y.index t) : X ≅ Y where
  hom t := (LinearEquiv.funCongrLeft k k (e t).symm).toLinearMap
  inv t := (LinearEquiv.funCongrLeft k k (e t)).toLinearMap
  hom_inv_id := by funext t; ext x i; exact congrArg x ((e t).symm_apply_apply i)
  inv_hom_id := by funext t; ext x i; exact congrArg x ((e t).apply_symm_apply i)

noncomputable def familyLeftUnitor (X : ChannelFamily.{max u v} (Option S) k) :
    familyTensor I (familyUnit.{u,v} S k) X ≅ X := reindexFamily (leftUnitCopy I X)

noncomputable def familyRightUnitor (X : ChannelFamily.{max u v} (Option S) k) :
    familyTensor I X (familyUnit.{u,v} S k) ≅ X := reindexFamily (rightUnitCopy I X)

private theorem reindex_basis {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (i : α) :
    LinearEquiv.funCongrLeft k k e.symm (Pi.basisFun k α i) = Pi.basisFun k β (e i) := by
  classical
  funext j
  change Pi.basisFun k α i (e.symm j) = _
  simp [Pi.basisFun_apply, Pi.single_apply, e.symm_apply_eq]

theorem leftUnit_vector (X : ChannelFamily.{max u v} (Option S) k) (t : Option S)
    (x : X.index t → k) :
    (Finsupp.linearEquivFunOnFinite k k _)
      (fusionVector (X := (familyUnit.{u,v} S k).index) (Y := X.index) I
        ((outputs_global_left I t t).mpr rfl) (Pi.basisFun k _ ⟨⟨rfl⟩⟩) x) =
    (familyLeftUnitor I X).inv t x := by
  classical
  let L := fusionVector (X := (familyUnit.{u,v} S k).index) (Y := X.index) I
    ((outputs_global_left I t t).mpr rfl) (Pi.basisFun k _ ⟨⟨rfl⟩⟩)
  suffices (Finsupp.linearEquivFunOnFinite k k _).toLinearMap.comp L =
      (LinearEquiv.funCongrLeft k k (leftUnitCopy I X t)).toLinearMap from congrArg (fun m : (X.index t → k) →ₗ[k] (FusionCopies I (familyUnit.{u,v} S k).index X.index t → k) => m x) this
  apply (Pi.basisFun k _).ext
  intro i
  change Finsupp.linearEquivFunOnFinite k k _ (fusionVector I _ _ (Pi.basisFun k _ i)) =
    LinearEquiv.funCongrLeft k k (leftUnitCopy I X t) (Pi.basisFun k _ i)
  rw [fusionVector_basis]
  rw [Finsupp.linearEquivFunOnFinite_single, ← Pi.basisFun_apply]
  exact (reindex_basis (leftUnitCopy I X t).symm i).symm

theorem rightUnit_vector (X : ChannelFamily.{max u v} (Option S) k) (t : Option S)
    (x : X.index t → k) :
    (Finsupp.linearEquivFunOnFinite k k _)
      (fusionVector (X := X.index) (Y := (familyUnit.{u,v} S k).index) I
        ((outputs_global_right I t t).mpr rfl) x (Pi.basisFun k _ ⟨⟨rfl⟩⟩)) =
    (familyRightUnitor I X).inv t x := by
  classical
  let L := (fusionVector (X := X.index) (Y := (familyUnit.{u,v} S k).index) I
    ((outputs_global_right I t t).mpr rfl)).flip (Pi.basisFun k _ ⟨⟨rfl⟩⟩)
  suffices (Finsupp.linearEquivFunOnFinite k k _).toLinearMap.comp L =
      (LinearEquiv.funCongrLeft k k (rightUnitCopy I X t)).toLinearMap from congrArg (fun m : (X.index t → k) →ₗ[k] (FusionCopies I X.index (familyUnit.{u,v} S k).index t → k) => m x) this
  apply (Pi.basisFun k _).ext
  intro i
  change Finsupp.linearEquivFunOnFinite k k _ (fusionVector I _ (Pi.basisFun k _ i) _) =
    LinearEquiv.funCongrLeft k k (rightUnitCopy I X t) (Pi.basisFun k _ i)
  rw [fusionVector_basis, Finsupp.linearEquivFunOnFinite_single, ← Pi.basisFun_apply]
  exact (reindex_basis (rightUnitCopy I X t).symm i).symm

theorem familyLeftUnitor_inv_natural {X Y : ChannelFamily.{max u v} (Option S) k} (f : X ⟶ Y) :
    (familyLeftUnitor I X).inv ≫ familyTensorMap I (𝟙 (familyUnit.{u,v} S k)) f =
      f ≫ (familyLeftUnitor I Y).inv := by
  funext t
  ext x i
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I _ _ t
    ((Finsupp.linearEquivFunOnFinite k k _).symm ((familyLeftUnitor I X).inv t x))) i =
    (familyLeftUnitor I Y).inv t (f t x) i
  rw [← leftUnit_vector, LinearEquiv.symm_apply_apply, tensorCopiesMap_fusionVector]
  exact congrFun (leftUnit_vector I Y t (f t x)) i

theorem familyRightUnitor_inv_natural {X Y : ChannelFamily.{max u v} (Option S) k} (f : X ⟶ Y) :
    (familyRightUnitor I X).inv ≫ familyTensorMap I f (𝟙 (familyUnit.{u,v} S k)) =
      f ≫ (familyRightUnitor I Y).inv := by
  funext t
  ext x i
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I _ _ t
    ((Finsupp.linearEquivFunOnFinite k k _).symm ((familyRightUnitor I X).inv t x))) i =
    (familyRightUnitor I Y).inv t (f t x) i
  rw [← rightUnit_vector, LinearEquiv.symm_apply_apply, tensorCopiesMap_fusionVector]
  exact congrFun (rightUnit_vector I Y t (f t x)) i

theorem familyLeftUnitor_natural {X Y : ChannelFamily.{max u v} (Option S) k} (f : X ⟶ Y) :
    familyTensorMap I (𝟙 (familyUnit.{u,v} S k)) f ≫ (familyLeftUnitor I Y).hom =
      (familyLeftUnitor I X).hom ≫ f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, familyLeftUnitor_inv_natural, Category.assoc]
  simp

theorem familyRightUnitor_natural {X Y : ChannelFamily.{max u v} (Option S) k} (f : X ⟶ Y) :
    familyTensorMap I f (𝟙 (familyUnit.{u,v} S k)) ≫ (familyRightUnitor I Y).hom =
      (familyRightUnitor I X).hom ≫ f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, familyRightUnitor_inv_natural, Category.assoc]
  simp

end TYSemigroups.Diagram
