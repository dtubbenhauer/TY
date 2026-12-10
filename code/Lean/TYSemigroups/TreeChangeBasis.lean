import TYSemigroups.GlobalTreeChange
import TYSemigroups.DualTreeSpan
import TYSemigroups.TreePairIndependence
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Coordinate change for arbitrary fusion trees, Lemma 5C.3

The change on coefficient families is a linear equivalence. It sends the unit
vector of each labelled tree to the unique expansion of its projection in
the other tree. Thus it is a change of coordinates for the actual morphisms.
-/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

include hτ in
/-- Fixing the outgoing tree to a strand makes tree-pair independence
the linear independence of fusion projections. -/
theorem projections_linearIndependent (T : FreeMagma (Option S)) (a : Option S) :
    LinearIndependent k (fun p : FusionProjection I T a => p.project D) := by
  let single : FusionProjection I T a → Pairs I T (.of a) := fun p => ⟨a,p,.leaf a⟩
  have hinj : Function.Injective single := by
    intro p q h
    change (⟨a,p,.leaf a⟩ : Pairs I T (.of a)) = ⟨a,q,.leaf a⟩ at h
    simpa using h
  have hli := (globalPairMap_linearIndependent I χ τ hτ T (.of a)).comp single hinj
  have eq : (pairMap D ∘ single) = (fun p : FusionProjection I T a => p.project D) := by
    funext p
    exact compQ_id_right D _
  rwa [eq] at hli

noncomputable def projectionBasis (T : FreeMagma (Option S)) (a : Option S) :
    Basis (FusionProjection I T a) k (projectionSpan D T a) :=
  Basis.span (projections_linearIndependent I χ hτ T a)

private theorem castQ_comp_inv {U V X : Word S} (h : U = V) (f : Hom D V X) :
    castQ h rfl (castQ h.symm rfl f) = f := by cases h; rfl

include hτ in
/-- Restricting boundary transport gives precisely the other projection space. -/
theorem projectionSpan_map {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') (a : Option S) :
    (projectionSpan D T a).map (castQ h rfl).toLinearMap = projectionSpan D T' a := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact project_mem_of_sameWord I χ hτ h p
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    exact ⟨_, project_mem_of_sameWord I χ hτ h.symm q, castQ_comp_inv I χ h _⟩

/-- The actual invertible change of coordinates between the fusion families.
Finitely supported vectors use the channel labels of the respective tree. -/
noncomputable def changeCoordinates {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') (a : Option S) :
    (FusionProjection I T a →₀ k) ≃ₗ[k] (FusionProjection I T' a →₀ k) :=
  (projectionBasis I χ hτ T a).repr.symm |>.trans
    ((castQ h rfl).ofSubmodules _ _ (projectionSpan_map I χ hτ h a)) |>.trans
      (projectionBasis I χ hτ T' a).repr

/-- Reading the changed coordinates in the target basis gives the original
tree projection, with just its boundary transported. -/
theorem changeCoordinates_realizes {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') {a : Option S} (p : FusionProjection I T a) :
    (((projectionBasis I χ hτ T' a).repr.symm
      (changeCoordinates I χ hτ h a (Finsupp.single p 1))) : Hom D (fusionWord T') (.one a)) =
      castQ h rfl (p.project D) := by
  rw [changeCoordinates, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply]
  exact congrArg (castQ h rfl) (by
    rw [← Basis.repr_self (projectionBasis I χ hτ T a) p, LinearEquiv.symm_apply_apply]
    exact Basis.span_apply _ _)

include hτ in
/-- Applying tree-pair independence with a source strand does the same for inclusions. -/
theorem inclusions_linearIndependent (T : FreeMagma (Option S)) (a : Option S) :
    LinearIndependent k (fun p : FusionProjection I T a => p.includeTree D) := by
  let single : FusionProjection I T a → Pairs I (.of a) T := fun p => ⟨a,.leaf a,p⟩
  have hinj : Function.Injective single := by
    intro p q h
    change (⟨a,.leaf a,p⟩ : Pairs I (.of a) T) = ⟨a,.leaf a,q⟩ at h
    simpa using h
  have hli := (globalPairMap_linearIndependent I χ τ hτ (.of a) T).comp single hinj
  have eq : (pairMap D ∘ single) = (fun p : FusionProjection I T a => p.includeTree D) := by
    funext p
    exact compQ_id_left D _
  rwa [eq] at hli

private abbrev inclSpan (T : FreeMagma (Option S)) (a : Option S) :=
  Submodule.span k (Set.range (fun p : FusionProjection I T a => p.includeTree D))

noncomputable def inclusionBasis (T : FreeMagma (Option S)) (a : Option S) :
    Basis (FusionProjection I T a) k (inclSpan I χ (τ := τ) T a) :=
  Basis.span (inclusions_linearIndependent I χ hτ T a)

include hτ in
private theorem inclSpan_map {T T' : FreeMagma (Option S)} (h : fusionWord T = fusionWord T')
    (a : Option S) : (inclSpan I χ (τ := τ) T a).map (castQ rfl h).toLinearMap =
    inclSpan I χ (τ := τ) T' a := by
  have mem {L M : FreeMagma (Option S)} (hw : fusionWord L = fusionWord M) (p : FusionProjection I L a) :=
    include_mem_of_project_mem D hw (fun _ q => project_mem_of_sameWord I χ hτ hw.symm q) p
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact mem h p
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    refine ⟨_, mem h.symm q, ?_⟩
    have inv {U V X : Word S} (hc : U = V) (f : Hom D X V) :
        castQ rfl hc (castQ rfl hc.symm f) = f := by cases hc; rfl
    exact inv h _

/-- The invertible change for splitting trees in the opposite Hom-space. -/
noncomputable def changeSplittingCoordinates {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') (a : Option S) :
    (FusionProjection I T a →₀ k) ≃ₗ[k] (FusionProjection I T' a →₀ k) :=
  (inclusionBasis I χ hτ T a).repr.symm |>.trans
    ((castQ rfl h).ofSubmodules _ _ (inclSpan_map I χ hτ h a)) |>.trans
      (inclusionBasis I χ hτ T' a).repr

theorem changeSplittingCoordinates_realizes {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') {a : Option S} (p : FusionProjection I T a) :
    (((inclusionBasis I χ hτ T' a).repr.symm
      (changeSplittingCoordinates I χ hτ h a (Finsupp.single p 1))) : Hom D (.one a) (fusionWord T')) =
      castQ rfl h (p.includeTree D) := by
  rw [changeSplittingCoordinates, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply]
  exact congrArg (castQ rfl h) (by
    rw [← Basis.repr_self (inclusionBasis I χ hτ T a) p, LinearEquiv.symm_apply_apply]
    exact Basis.span_apply _ _)

end TYSemigroups.Diagram.FusionProjection
