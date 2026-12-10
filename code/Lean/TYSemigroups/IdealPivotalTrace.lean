import TYSemigroups.IdealDiagramTrace
import TYSemigroups.LocalPivotalClassification

/-! For every pivotal sign, close every local ambient diagram at the strand
of the ideal identity. The semigroup may be nonunital; if it is a monoid
with a proper group ideal, this strand still carries the local identity. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "K" => Mat_ (ErasedWord.Object (globalRelations J χ τ))
local notation "F" => sumInclusion I χ H
local notation "C" => LocalImage I χ H
local notation "B" => closureBoundary I χ (τ := τ)
local notation "j" ρ => Equiv.symm (ErasedWord.localPivotalEquiv χ H) ρ
noncomputable local instance idealTraceMon : MonoidalCategory K := ErasedWord.additiveMonoidalCategory J χ H
noncomputable local instance idealTraceRigid : RigidCategory K := ErasedWord.groupIdealAdditiveRigid χ H

/-- Right pivotal closure of a local ambient endomorphism at the ideal identity. -/
noncomputable abbrev idealRightTrace (ρ : Pivotal.Sign k) {X : C} (f : X.obj ⟶ X.obj) : B ⟶ B :=
  includedRightTrace I χ (j ρ) f

/-- Left pivotal closure of a local ambient endomorphism at the ideal identity. -/
noncomputable abbrev idealLeftTrace (ρ : Pivotal.Sign k) {X : C} (f : X.obj ⟶ X.obj) : B ⟶ B :=
  includedLeftTrace I χ (j ρ) f

/-- Every local coupon has the same two full closures in the ambient diagram category. -/
theorem idealTrace_spherical (ρ : Pivotal.Sign k) {X : C} (f : X.obj ⟶ X.obj) :
    idealRightTrace I χ ρ (X := X) f = idealLeftTrace I χ ρ (X := X) f :=
  (F).congr_map (ErasedWord.localPivotal_spherical χ H (j ρ) _)

/-- On every included coupon the right ambient closure is the image of its
computed group-diagram closure. -/
theorem idealRightTrace_map (ρ : Pivotal.Sign k) {X : K} (f : X ⟶ X) :
    idealRightTrace I χ ρ (X := (F).toEssImage.obj X) ((F).map f) =
      (F).map (PivotalTrace.right ((j ρ).val.app X) f) := includedRightTrace_map I χ _ f

/-- The corresponding compatibility for the left closure. -/
theorem idealLeftTrace_map (ρ : Pivotal.Sign k) {X : K} (f : X ⟶ X) :
    idealLeftTrace I χ ρ (X := (F).toEssImage.obj X) ((F).map f) =
      (F).map (PivotalTrace.left ((j ρ).val.app X) f) := includedLeftTrace_map I χ _ f

end TYSemigroups.Diagram.IdealRelabelling
