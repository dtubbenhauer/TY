import TYSemigroups.DrinfeldChannels
import TYSemigroups.DrinfeldCrossingEntry
import TYSemigroups.DrinfeldNaturality
import TYSemigroups.SingletonPivotalChannel
import TYSemigroups.LocalPivotalClassification

/-! Read the same crossed cap on the reduced additive category, with the
actual restricted mathlib braiding and the pairings used to define its pivot. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Drinfeld
open Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Fintype A] [Semigroup S] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => ErasedWord.simpleSum J χ (τ := τ)
local notation "T" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)
local notation "κ" => ErasedWord.sumAppendContract J χ τ
local notation "M₀" => Mat_.embedding (Object D₀)
attribute [local instance] Braiding.reducedMonoidal

local notation "M" => DualChannels.erasedMutual χ H
local notation "S₀" => ErasedWord.singletonMutual J χ

/-- Cap coefficient on the singleton summands of the rigid additive diagram
category. The two exact pairings are the ones used in its §7D strand bidual. -/
theorem reduced_crossing_cap (c : (additiveSemigroupal D).Braiding) (x : Option A) :
    let hc := commutative_of_braiding I χ H c
    let P := S₀ (M x)
    ((localRestrictionEquiv I χ hc c).braiding P.X P.Y).hom ≫ P.p.evaluation' =
      (weight χ (parametersOfDiagram I χ H c).β x : k) • P.q.evaluation' := by
  let hc := commutative_of_braiding I χ H c
  let b := restrictionEquiv I χ H hc c
  have hb : (parametersOfDiagram J χ H b).β = (parametersOfDiagram I χ H c).β :=
    congrFun (restriction_coefficients I χ H hc c).2.2.2 1
  let y := DualChannels.dualLabel x
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp only [Mat_.comp_apply]
  change (∑ j : PUnit.{1} × PUnit.{1}, _) = _
  rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit)]
  change (((localRestrictionEquiv I χ hc c).braiding (B x) (B y)).hom (.unit,.unit) (.unit,.unit)) ≫
    (S₀ (M x)).p.evaluation' (.unit,.unit) .unit =
    (weight χ (parametersOfDiagram I χ H c).β x : k) • (S₀ (M x)).q.evaluation' (.unit,.unit) .unit
  rw [reduced_crossing_entry I χ c x y]
  let L := ErasedWord.pairingBoundary J χ (τ := τ) x y
  let R := ErasedWord.pairingBoundary J χ (τ := τ) y x
  change (L.hom ≫ _ ≫ R.inv) ≫ _ = _
  simp only [ErasedWord.singletonMutual, ErasedWord.singletonSumPairing,
    ErasedWord.finiteSumExactPairing, ErasedWord.sumCap, dif_pos rfl, eqToHom_refl,
    Category.id_comp, DualChannels.erasedMutual, ErasedWord.singleStrandPairing_cap]
  change (L.hom ≫ _ ≫ R.inv) ≫ R.hom ≫ _ = _ • (L.hom ≫ _)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Linear.comp_smul]
  exact congrArg (fun f => L.hom ≫ f) ((crossing_cap χ b x).trans (by rw [hb]))

noncomputable local instance localRigid : RigidCategory C := ErasedWord.groupIdealAdditiveRigid χ H
local instance localAdd : MonoidalPreadditive C := ErasedWord.additiveMonoidalPreadditive J χ H
local instance localLin : MonoidalLinear k C := ErasedWord.additiveMonoidalLinear J χ H

/-- The actual Drinfeld component of the restriction of an arbitrary ambient
braiding, in the chosen bidual coordinates of §7D. -/
theorem component_on_strand (c : (additiveSemigroupal D).Braiding) (x : Option A) :
    let hc := commutative_of_braiding I χ H c
    Pivotal.drinfeldComponent (localRestrictionEquiv I χ hc c) (B x) =
      (weight χ (parametersOfDiagram I χ H c).β x : k) • (ErasedWord.strandBidual χ H x).hom := by
  let P := S₀ (M x)
  let b := localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c
  have e := Pivotal.drinfeldComponent_eq_pairBidual b P.p P.q _ (reduced_crossing_cap I χ c x)
  have h : PivotalTrace.pairBidual P.p P.q = ErasedWord.strandBidual χ H x := by cases x <;> rfl
  rw [h] at e
  exact e

/-- The positive crossing gives β, with target the actual second dual of m. -/
theorem red_component (c : (additiveSemigroupal D).Braiding) :
    Pivotal.drinfeldComponent (localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c)
      (B none) = ((parametersOfDiagram I χ H c).β : k) • (ErasedWord.strandBidual χ H none).hom :=
  component_on_strand I χ c none

/-- The black Drinfeld component is the diagonal bicharacter in bidual coordinates. -/
theorem black_component (c : (additiveSemigroupal D).Braiding) (a : A) :
    Pivotal.drinfeldComponent (localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c)
      (B (some a)) = χ.value a a • (ErasedWord.strandBidual χ H (some a)).hom :=
  component_on_strand I χ c (some a)

end TYSemigroups.Diagram.Drinfeld
