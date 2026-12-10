import TYSemigroups.ErasedEvaluation
import TYSemigroups.WordUnitComparison

/-! Fixed combs on reduced boundaries factor each basis morphism through its
reduced root strand. A root labelled by the global unit is the empty word. -/

open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ
local notation "C" => fixedComb D
attribute [local instance] CombFamily.finiteIndex

/-- The fixed projection ends at the reduced root (the empty list at the global unit). -/
noncomputable def rootProjection (U : ErasedWord S) (t : Option S)
    (a : (C).Index (rep U) t) : Hom D U (strand t) :=
  ((C).P a : pos D (rep U) ⟶ pos D (.one t)) ≫
    eqToHom (congrArg (pos D) (rep_strand t).symm)

/-- The splitting tree starts at the reduced root. -/
noncomputable def rootInclusion (V : ErasedWord S) (t : Option S)
    (b : (C).Index (rep V) t) : Hom D (strand t) V :=
  eqToHom (congrArg (pos D) (rep_strand t)) ≫
    ((C).J b : pos D (.one t) ⟶ pos D (rep V))

variable (hτ : (Fintype.card A : k) * τ^2 = 1)

/-- A reduced tree-basis vector is the diagram that first projects from the
source tree, then splits out to the target tree of the same root. -/
@[simp] theorem treeBasis_apply (U V : ErasedWord S) (p : FixedPairs I χ τ (rep U) (rep V)) :
    treeBasis I χ τ hτ U V p = compQ D (rootProjection I χ τ U p.1 p.2.1)
      (rootInclusion I χ τ V p.1 p.2.2) := by
  rw [treeBasis, fixedTreeBasis_apply]
  change ((C).P p.2.1 : pos D (rep U) ⟶ pos D (.one p.1)) ≫ ((C).J p.2.2 : pos D (.one p.1) ⟶ pos D (rep V)) =
    (((C).P p.2.1 : pos D (rep U) ⟶ pos D (.one p.1)) ≫ eqToHom (congrArg (pos D) (rep_strand p.1).symm)) ≫
    eqToHom (congrArg (pos D) (rep_strand p.1)) ≫ ((C).J p.2.2 : pos D (.one p.1) ⟶ pos D (rep V))
  simp

open scoped Classical in
/-- The empty word contributes exactly the global-unit summand to (5D.4). -/
theorem empty_channel_card (t : Option S) :
    Fintype.card ((C).Index (rep ([] : ErasedWord S)) t) = if t = some 1 then 1 else 0 := by
  classical
  change Fintype.card ((C).Index (.one (some 1)) t) = _
  refine (Fintype.card_congr (globalStrandCopy I χ (τ := τ) t)).symm.trans ?_
  change Fintype.card (ULift (PLift (t = some 1))) = _
  rw [Fintype.card_ulift]
  by_cases h : t = some 1
  · letI : Unique (PLift (t = some 1)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [h]
  · letI : IsEmpty (PLift (t = some 1)) := ⟨fun p => h p.down⟩
    simp [h]

include hτ in
/-- From the empty boundary the dimension counts precisely the target trees
with global-unit root. -/
theorem finrank_from_empty (V : ErasedWord S) :
    Module.finrank k (Hom D [] V) = Fintype.card ((C).Index (rep V) (some 1)) := by
  classical
  rw [treeDimension I χ τ hτ]
  simp [empty_channel_card I χ τ, ite_mul]

include hτ in
/-- To the empty boundary the dimension counts the source trees with
global-unit root. -/
theorem finrank_to_empty (U : ErasedWord S) :
    Module.finrank k (Hom D U []) = Fintype.card ((C).Index (rep U) (some 1)) := by
  classical
  rw [treeDimension I χ τ hτ]
  simp [empty_channel_card I χ τ, mul_ite]

end TYSemigroups.Diagram.ErasedWord
