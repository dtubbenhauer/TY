import TYSemigroups.DualChannelIndices
import TYSemigroups.MonomialComponents
import TYSemigroups.RedDuality
import TYSemigroups.BlackDuality
import TYSemigroups.DualPairMates
import TYSemigroups.WholeGroupIdeal

/-! The evaluation of a tensor pair restricted to a fusion channel.
All vertex maps are morphisms in the local TY diagram quotient. -/
namespace TYSemigroups.Diagram.DualChannels

noncomputable section

open CategoryTheory MonoidalCategory
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]

variable (χ : TYBicharacter A k) {τ : k}
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "unitL" => some (1 : A)

theorem bend_channel {x y t : Option A} (h : out x y t) : out (dualLabel x) t y := by
  cases x <;> cases y <;> cases t <;> simp_all [out, outputs, FusionRules.simple, dualLabel, GroupIdeal.whole, mul_assoc, mul_left_comm, mul_comm]

theorem eval_channel (x : Option A) : out (dualLabel x) x unitL := by
  cases x <;> simp [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel]

private theorem unit_channel (x : Option A) : out unitL x x := by
  cases x <;> simp [out, outputs, FusionRules.simple]

noncomputable def projection {x y t : Option A} (h : out x y t) :=
  ofRaw D (.proj x y ⟨t,h⟩)
noncomputable def splitting {x y t : Option A} (h : out x y t) :=
  ofRaw D (.incl x y ⟨t,h⟩)

private abbrev idS (x : Option A) := ofRaw D (.id (.one x))
local infixr:75 " ≫d " => compQ D
local infix:85 " ⊗d " => tensorQ D

private abbrev L {x y z l t : Option A} (hl : out x y l) (ht : out l z t) :=
  (projection χ hl ⊗d idS χ z) ≫d projection χ ht
private abbrev R {x y z r t : Option A} (hr : out y z r) (ht : out x r t) :=
  (idS χ x ⊗d projection χ hr) ≫d projection χ ht

private theorem row_monomial {x y z l r t : Option A}
    (hl : out x y l) (htl : out l z t) (hr : out y z r) (htr : out x r t)
    (h : x.isSome ∨ y.isSome ∨ z.isSome) :
    R χ (τ := τ) hr htr = ChannelKernels.forward χ τ x y z t l r • L χ hl htl := by
  have loc (a : Option A) : localLabel J a = a := by
    cases a with
    | none => rfl
    | some a => exact congrArg some ((GroupIdeal.whole A).retraction_incl a)
  simp only [L,R, projection, idS, tensorQ_ofRaw, compQ_ofRaw]
  have H := rightRow_eq_forward_smul J χ τ x y z t ⟨⟨l,hl⟩,htl⟩ ⟨⟨r,hr⟩,htr⟩ h
  simpa only [loc] using H

-- In each row below the only possible scalar with a black leg is the
-- bicharacter at a unit argument.
private theorem outside_row {x y t : Option A} (h : out x y t) :
    R χ (τ := τ) (bend_channel h) (eval_channel y) =
    L χ (reverse_channel h) (eval_channel t) := by
  have mono : (dualLabel y).isSome ∨ (dualLabel x).isSome ∨ t.isSome := by cases x <;> cases y <;> cases t <;> simp_all [out, outputs, FusionRules.simple, dualLabel, GroupIdeal.whole, mul_assoc, mul_left_comm, mul_comm]
  rw [row_monomial χ _ _ _ _ mono]
  suffices ChannelKernels.forward χ τ (dualLabel y) (dualLabel x) t unitL (dualLabel t) y = 1 by
    rw [this, one_smul]
  cases x <;> cases y <;> cases t <;>
    simp_all [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel, ChannelKernels.forward,
      VertexGauge.RawCoefficients.entry, VertexGauge.RawCoefficients.normalized,
      VertexGauge.RawCoefficients.admissible, VertexGauge.RawCoefficients.scalar, mul_assoc, mul_left_comm, mul_comm]

private theorem inner_row {x y t : Option A} (h : out x y t) (hb : x.isSome ∨ y.isSome) :
    L χ (τ := τ) (eval_channel x) (unit_channel y) = R χ h (bend_channel h) := by
  have mono : (dualLabel x).isSome ∨ x.isSome ∨ y.isSome := hb.elim (fun q => .inr (.inl q)) (fun q => .inr (.inr q))
  rw [row_monomial χ _ _ _ _ mono]
  suffices ChannelKernels.forward χ τ (dualLabel x) x y y unitL t = 1 by rw [this, one_smul]
  cases x <;> cases y <;> cases t <;>
    simp_all [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel, ChannelKernels.forward,
      VertexGauge.RawCoefficients.entry, VertexGauge.RawCoefficients.normalized,
      VertexGauge.RawCoefficients.admissible, VertexGauge.RawCoefficients.scalar, mul_assoc, mul_left_comm, mul_comm]

private theorem cancel_right {x y z t b : Option A} (h : out y z t) (h' : out x t b) :
    (idS χ x ⊗d splitting χ h) ≫d R χ h h' = projection χ h' := by
  unfold R
  rw [← compQ_assoc, ← tensorQ_interchange]
  change compQ D (tensorQ D (compQ D (idS χ x) (idS χ x))
    (compQ D (ofRaw D (.incl y z ⟨t,h⟩)) (ofRaw D (.proj y z ⟨t,h⟩)))) _ = _
  rw [compQ_id_left, vertex_cancel]
  have hi := (wordSemigroupal D).tensor_id (Object.mk (.one x)) (Object.mk (.one t))
  change tensorQ D (idS χ x) (idS χ t) = _ at hi
  rw [hi]
  exact compQ_id_left _ _

private theorem red_inner (a : A) (h : out none none (some a)) :
    (idS χ none ⊗d splitting χ h) ≫d L χ (eval_channel none) (unit_channel none) =
      τ • projection χ (bend_channel h) := by
  classical
  let q := redBlackIso D a
  let f := tensorQ D (idS χ none) (splitting χ h)
  let l := L χ (τ := τ) (eval_channel (none : Option A)) (unit_channel (none : Option A))
  have overlap := ThreeRedTrees.overlap_right_left J χ (τ := τ) (1 : A) a
  simp only [TYBicharacter.inverseFourier, TYBicharacter.value_one_left, mul_one] at overlap
  have hl : l = ThreeRedTrees.PL D 1 := by
    simp only [l, L, projection, idS, tensorQ_ofRaw, compQ_ofRaw]
    rfl
  have hh : compQ D (compQ D q.inv f) l = τ • idS χ none := by rw [hl]; exact overlap
  rw [compQ_assoc] at hh
  have hid : compQ D q.hom q.inv = ofRaw D (.id _) := q.hom_inv_id
  have hh' := congrArg (compQ D q.hom) hh
  rw [← compQ_assoc, hid, compQ_id_left, map_smul, compQ_id_right] at hh'
  exact hh'

private def overlapScalar (τ : k) (x y : Option A) := if x.isNone && y.isNone then τ else 1

private theorem inner_bend {x y t : Option A} (h : out x y t) :
    (idS χ (dualLabel x) ⊗d splitting χ h) ≫d L χ (eval_channel x) (unit_channel y) =
      overlapScalar τ x y • projection χ (bend_channel h) := by
  by_cases hb : x.isSome ∨ y.isSome
  · rw [inner_row χ h hb, cancel_right]
    cases x <;> cases y <;> simp_all [overlapScalar]
  · cases x <;> cases y <;> simp_all only [Option.isSome_some, Bool.true_eq, or_true,
      true_or, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true]
    cases t with
    | none => simp [out, outputs, FusionRules.simple] at h
    | some a => exact red_inner χ a h

/-- Scale of the chosen evaluation on a single simple. -/
def capScale (τ : k) (x : Option A) : k := if x.isNone then τ⁻¹ else 1

/-- The actual evaluation vertex on the positive representatives of local labels. -/
def cap (x : Option A) := capScale τ x • projection χ (τ := τ) (eval_channel x)

theorem cap_black (a : A) : cap χ (τ := τ) (some a) = (localBlackEvaluation J χ a).hom := by
  simp only [cap, capScale, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, one_smul]
  rfl

theorem cap_red : cap χ (τ := τ) none = RedDuality.cap J χ 1 rfl := rfl

/-- Evaluation of the nested tensor pairing on a splitting vertex. The inner cap consumes
the adjacent dual pair; the remaining outer cap lands on the local unit strand. -/
def tensorCapOnChannel {x y t : Option A} (h : out x y t) :=
  (idS χ (dualLabel y) ⊗d ((idS χ (dualLabel x) ⊗d splitting χ h) ≫d
    (cap χ x ⊗d idS χ y) ≫d projection χ (unit_channel y))) ≫d cap χ y

/-- The four channel coefficients obtained by evaluating the actual nested caps.
This equality characterizes the mate of the splitting vertex by evaluation. -/
theorem tensorCapOnChannel_eq {x y t : Option A} (h : out x y t)
    (hτ : (Fintype.card A : k) * τ^2 = 1) :
    tensorCapOnChannel χ h = coefficient τ x y •
      ((projection χ (reverse_channel h) ⊗d idS χ t) ≫d cap χ t) := by
  have hτ' : τ ≠ 0 := by intro hz; simp [hz] at hτ
  have hs : capScale τ y * (capScale τ x * overlapScalar τ x y) =
      coefficient τ x y * capScale τ t := by
    cases x <;> cases y <;> cases t <;>
      simp_all [capScale, overlapScalar, coefficient, out, outputs, FusionRules.simple, GroupIdeal.whole]
  unfold tensorCapOnChannel cap
  simp only [map_smul, LinearMap.smul_apply]
  rw [inner_bend χ h]
  simp only [map_smul, LinearMap.smul_apply]
  have ho := outside_row χ (τ := τ) h
  unfold R L at ho
  rw [ho]
  simpa only [smul_smul] using congrArg (fun a : k => a • L χ (τ := τ) (reverse_channel h) (eval_channel t)) hs

open ExactPairing

private theorem restrict_nested {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' T : C} [ExactPairing X X'] [ExactPairing Y Y'] (i : T ⟶ X ⊗ Y) :
    (Y' ⊗ X') ◁ i ≫ (tensorExactPairing X X' Y Y').evaluation' =
    (α_ Y' X' T).hom ≫ Y' ◁ (X' ◁ i ≫ (α_ X' X Y).inv ≫
      ε_ X X' ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Y' := by
  dsimp only [tensorExactPairing]
  monoidal

variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "objL" x => ErasedWord.pos D (Word.one x)

/-- The existing positive-word dual pairs, chosen simultaneously on all local simples. -/
def simplePairing (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    ExactPairing (objL x) (objL (dualLabel x)) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  cases x with
  | none => exact ErasedWord.redPositivePairing J χ hτ rfl
  | some a => exact ErasedWord.positiveBlackUnitPairing J χ hτ ⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩

theorem simplePairing_cap (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (simplePairing χ hτ x).evaluation' = cap χ x := by
  cases x with
  | none => rfl
  | some a => rw [cap_black]; rfl

theorem simplePairing_cup (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (simplePairing χ hτ x).coevaluation' = splitting χ (t := unitL) (x := x) (y := dualLabel x)
      (by cases x <;> simp [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel]) := by
  cases x <;> rfl

/-- The right mate of a splitting in the actual monoidal positive-word diagram category,
using the nested tensor exact pairing from the two chosen §7B cups and caps. -/
def splittingMate {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (objL (dualLabel y)) ⊗ (objL (dualLabel x)) ⟶ objL (dualLabel t) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  exact Pivotal.mate (simplePairing χ hτ t) (Pivotal.nested (simplePairing χ hτ x)
    (simplePairing χ hτ y)) (show (objL t) ⟶ (objL x) ⊗ (objL y) from splitting χ h)

theorem splittingMate_eq {x y t : Option A} (h : out x y t) :
    splittingMate χ hτ h = coefficient τ x y • projection χ (reverse_channel h) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  apply (Pivotal.Slides.mate (simplePairing χ hτ t) (Pivotal.nested (simplePairing χ hτ x)
    (simplePairing χ hτ y)) (show (objL t) ⟶ (objL x) ⊗ (objL y) from splitting χ h)).unique
  unfold Pivotal.Slides
  symm
  letI := simplePairing χ hτ x
  letI := simplePairing χ hτ y
  rw [restrict_nested]
  have ha : (α_ (objL (dualLabel y)) (objL (dualLabel x)) (objL t)).hom = 𝟙 _ := rfl
  have hb : (α_ (objL (dualLabel x)) (objL x) (objL y)).inv = 𝟙 _ := rfl
  rw [ha, hb, Category.id_comp, Category.id_comp]
  change compQ D (tensorQ D (idS χ (dualLabel y))
    (compQ D (tensorQ D (idS χ (dualLabel x)) (splitting χ h))
      (compQ D (tensorQ D (simplePairing χ hτ x).evaluation' (idS χ y)) (projection χ (unit_channel y)))))
      (simplePairing χ hτ y).evaluation' = compQ D
        (tensorQ D (coefficient τ x y • projection χ (reverse_channel h)) (idS χ t)) (simplePairing χ hτ t).evaluation'
  simp only [simplePairing_cap, map_smul, LinearMap.smul_apply]
  exact tensorCapOnChannel_eq χ h hτ

end
end TYSemigroups.Diagram.DualChannels
