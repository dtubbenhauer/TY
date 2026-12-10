import TYSemigroups.BraidingNormalForm
import TYSemigroups.ErasedDualChannels
import TYSemigroups.PivotalBends

/-! The positive crossing on a local simple followed by its evaluation.
All channel projections and both orientations of the cup and cap are those
of the diagram presentation. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- The projection out of the crossed pair reads the corresponding positive
crossing coefficient. The two projections have opposite orders of inputs. -/
theorem crossingAt_projection (c : (additiveSemigroupal D).Braiding)
    (x y : Option S) (o : outputs I x y) :
    compQ D (crossingAt I χ c x y)
      (ofRaw D (.proj y x ⟨o.val,swapAllowed I (commutative_of_braiding I χ H c) o.property⟩)) =
      ((normalCoefficients I χ (parametersOfDiagram I χ H c)).value I x y o.val : k) •
        ofRaw D (.proj x y o) := by
  classical
  let hc := commutative_of_braiding I χ H c
  let swap (t : outputs I x y) : outputs I y x := ⟨t.val,swapAllowed I hc t.property⟩
  rw [crossing_normal_form I χ H c, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single o]
  · simp only [map_smul, LinearMap.smul_apply, compQ_assoc]
    apply congrArg (_ • ·)
    change compQ D _ (compQ D (ofRaw D (.incl y x (swap o))) (ofRaw D (.proj y x (swap o)))) = _
    rw [vertex_cancel D y x (swap o), compQ_id_right]
  · intro t _ h
    have hne : swap t ≠ swap o := fun e => h (Subtype.ext (congrArg (fun u : outputs I y x => u.val) e))
    simp only [map_smul, LinearMap.smul_apply, compQ_assoc]
    change _ • compQ D _ (compQ D (ofRaw D (.incl y x (swap t))) (ofRaw D (.proj y x (swap o)))) = 0
    rw [vertex_orthogonal D y x (swap t) (swap o) hne, map_zero, smul_zero]
  · simp

end TYSemigroups.Diagram.Braiding

namespace TYSemigroups.Diagram.Drinfeld
open Braiding DualChannels
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "H" => hn.out
private abbrev posStrand (x : Option A) := ErasedWord.pos D (Word.one x)
local notation "B" => posStrand χ (τ := τ)
local notation "P" => additiveSemigroupal D
noncomputable local instance wordMon : MonoidalCategory (Object D) := ErasedWord.positiveMonoidal J χ H
local instance wordAdd : MonoidalPreadditive (Object D) := PivotalBends.positivePreadditive χ H
local instance wordLin : MonoidalLinear k (Object D) := PivotalBends.positiveLinear χ H

/-- The coefficient selected by the unit channel in the crossed cap. -/
noncomputable def weight (β : kˣ) : Option A → kˣ
  | none => β
  | some a => χ.pairing a a

private theorem weight_at_unit (c : (P).Braiding) (x : Option A) :
    (normalCoefficients J χ (parametersOfDiagram J χ H c)).value J x (dualLabel x) (some 1) =
      weight χ (parametersOfDiagram J χ H c).β x := by
  have ret (a : A) : (J).retraction a = a := (J).retraction_incl a
  cases x with
  | none =>
    change _ / _ = _
    rw [ret, (parametersOfDiagram J χ H c).toRefinement.q_one, div_one]
    rfl
  | some a =>
    change χ.pairing ((J).retraction a) ((J).retraction a⁻¹) = χ.pairing a a
    rw [ret, ret, inv_eq_of_mul_eq_one_right (exponent_two_of_braiding J χ H c a)]

private theorem opposite_cap (x : Option A) :
    (oppositeSimplePairing χ H x).evaluation' =
      capScale τ x • projection χ (τ := τ) (x := x) (y := dualLabel x) (t := some 1)
        (swapAllowed J mul_comm (eval_channel x)) := by
  cases x with
  | none => rfl
  | some a =>
    rw [show capScale τ (some a) = 1 from rfl, one_smul]
    rfl

/-- Slide the actual positive crossing into the cap in the two specified
strand pairings. The black label is paired with its inverse. -/
theorem crossing_cap (c : (P).Braiding) (x : Option A) :
    (show B x ⊗ B (dualLabel x) ⟶ B (dualLabel x) ⊗ B x from crossingAt J χ c x (dualLabel x)) ≫
      (simplePairing χ H x).evaluation' =
    (weight χ (parametersOfDiagram J χ H c).β x : k) • (oppositeSimplePairing χ H x).evaluation' := by
  let o : outputs J x (dualLabel x) := ⟨some 1,swapAllowed J mul_comm (eval_channel x)⟩
  have proj := crossingAt_projection J χ H c x (dualLabel x) o
  change compQ D _ (ofRaw D (.proj _ _ _)) = _ • ofRaw D (.proj _ _ o) at proj
  rw [simplePairing_cap, opposite_cap]
  unfold cap projection
  let e : outputs J (dualLabel x) x := ⟨some 1, eval_channel x⟩
  change compQ D (crossingAt J χ c x (dualLabel x)) (capScale τ x • ofRaw D (.proj (dualLabel x) x e)) =
    (weight χ (parametersOfDiagram J χ H c).β x : k) • capScale τ x • ofRaw D (.proj x (dualLabel x) o)
  rw [map_smul]
  have eq : compQ D (crossingAt J χ c x (dualLabel x)) (ofRaw D (.proj (dualLabel x) x e)) =
      (weight χ (parametersOfDiagram J χ H c).β x : k) • ofRaw D (.proj x (dualLabel x) o) := by
    refine proj.trans ?_
    exact congrArg (fun r : kˣ => (r : k) • ofRaw D (.proj x (dualLabel x) o)) (weight_at_unit χ c x)
  rw [eq, smul_comm]

/-- The structural Drinfeld diagram in the mutually dual simple coordinates.
The right unitor opens space for the opposite cup; after reassociation the
original positive crossing meets the first cap, followed by the left unitor. -/
noncomputable def strandMap (c : (P).Braiding) (x : Option A) : B x ⟶ B x :=
  (ρ_ (B x)).inv ≫ (B x) ◁ (oppositeSimplePairing χ H x).coevaluation' ≫
    (α_ (B x) (B (dualLabel x)) (B x)).inv ≫
    ((show B x ⊗ B (dualLabel x) ⟶ B (dualLabel x) ⊗ B x from crossingAt J χ c x (dualLabel x)) ≫
      (simplePairing χ H x).evaluation') ▷ (B x) ≫ (λ_ (B x)).hom

/-- The unit channel in the Drinfeld diagram gives β on red and χ(a,a)
on black. The rest of the diagram is the snake of the opposite pairing. -/
theorem strandMap_eq (c : (P).Braiding) (x : Option A) :
    strandMap χ c x = (weight χ (parametersOfDiagram J χ H c).β x : k) • 𝟙 (B x) := by
  unfold strandMap
  rw [crossing_cap χ c x]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  apply congrArg (_ • ·)
  have h := (oppositeSimplePairing χ H x).coevaluation_evaluation'
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun f => (ρ_ (B x)).inv ≫ f ≫ (λ_ (B x)).hom) h

end TYSemigroups.Diagram.Drinfeld
