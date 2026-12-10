import TYSemigroups.DualChannels
import TYSemigroups.FixedTreeBasis

/-! Evaluation of the two fusion-tree overlaps in (7E.3). The incoming
tree inserts the identity channel at the left or right. Projecting the
remaining two outputs detects the coefficient of the outgoing split. -/
namespace TYSemigroups.Diagram.VertexSlides
open DualChannels
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
variable (χ : TYBicharacter A k) {τ : k}
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "e" => some (1 : A)
local infixr:75 " ≫d " => compQ D
local infix:85 " ⊗d " => tensorQ D
private abbrev ident (x : Option A) := ofRaw D (.id (.one x))

theorem bendRight_channel {x y t : Option A} (h : out x y t) : out t (dualLabel y) x := by
  cases x <;> cases y <;> cases t <;> simp_all [out, outputs, FusionRules.simple,
    GroupIdeal.whole, dualLabel, mul_assoc, mul_left_comm, mul_comm]

theorem coeval_channel (x : Option A) : out x (dualLabel x) e := by
  cases x <;> simp [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel]

private theorem unitL (x : Option A) : out e x x := by
  cases x <;> simp [out, outputs, FusionRules.simple]
private theorem unitR (x : Option A) : out x e x := by
  cases x <;> simp [out, outputs, FusionRules.simple]

private abbrev L {x y z l t : Option A} (hl : out x y l) (ht : out l z t) :=
  (projection χ hl ⊗d ident χ z) ≫d projection χ ht
private abbrev R {x y z r t : Option A} (hr : out y z r) (ht : out x r t) :=
  (ident χ x ⊗d projection χ hr) ≫d projection χ ht
private abbrev IL {x y z l t : Option A} (hl : out x y l) (ht : out l z t) :=
  splitting χ ht ≫d (splitting χ hl ⊗d ident χ z)
private abbrev IR {x y z r t : Option A} (hr : out y z r) (ht : out x r t) :=
  splitting χ ht ≫d (ident χ x ⊗d splitting χ hr)

private theorem same_left {x y z l t : Option A} (hl : out x y l) (ht : out l z t) :
    IL χ (τ := τ) hl ht ≫d L χ hl ht = ident χ t := by
  change compQ D (compQ D _ _) (compQ D _ _) = _
  rw [compQ_assoc, ← compQ_assoc D (tensorQ D _ _) (tensorQ D _ _) _, ← tensorQ_interchange]
  change _ ≫d (tensorQ D (compQ D (splitting χ hl) (projection χ hl))
    (compQ D (ident χ z) (ident χ z))) ≫d _ = _
  rw [show compQ D (splitting χ hl) (projection χ hl) = ident χ l from vertex_cancel D x y ⟨l,hl⟩,
    compQ_id_left]
  have hi := (wordSemigroupal D).tensor_id (Object.mk (.one l)) (Object.mk (.one z))
  change tensorQ D (ident χ l) (ident χ z) = _ at hi
  rw [hi]
  change compQ D _ (compQ D (ofRaw D (.id _)) _) = _
  rw [compQ_id_left]
  exact vertex_cancel D l z ⟨t,ht⟩

private theorem same_right {x y z r t : Option A} (hr : out y z r) (ht : out x r t) :
    IR χ (τ := τ) hr ht ≫d R χ hr ht = ident χ t := by
  change compQ D (compQ D _ _) (compQ D _ _) = _
  rw [compQ_assoc, ← compQ_assoc D (tensorQ D _ _) (tensorQ D _ _) _, ← tensorQ_interchange]
  change _ ≫d (tensorQ D (compQ D (ident χ x) (ident χ x))
    (compQ D (splitting χ hr) (projection χ hr))) ≫d _ = _
  rw [show compQ D (splitting χ hr) (projection χ hr) = ident χ r from vertex_cancel D y z ⟨r,hr⟩,
    compQ_id_left]
  have hi := (wordSemigroupal D).tensor_id (Object.mk (.one x)) (Object.mk (.one r))
  change tensorQ D (ident χ x) (ident χ r) = _ at hi
  rw [hi]
  change compQ D _ (compQ D (ofRaw D (.id _)) _) = _
  rw [compQ_id_left]
  exact vertex_cancel D x r ⟨t,ht⟩

private theorem mono_row {x y z l r t : Option A} (hl : out x y l) (htl : out l z t)
    (hr : out y z r) (htr : out x r t) (hb : x.isSome ∨ y.isSome ∨ z.isSome) :
    R χ (τ := τ) hr htr = ChannelKernels.forward χ τ x y z t l r • L χ hl htl := by
  have loc (a : Option A) : localLabel J a = a := by
    cases a with
    | none => rfl
    | some a => exact congrArg some ((GroupIdeal.whole A).retraction_incl a)
  simp only [L, R, projection, ident, tensorQ_ofRaw, compQ_ofRaw]
  simpa only [loc] using rightRow_eq_forward_smul J χ τ x y z t
    ⟨⟨l,hl⟩,htl⟩ ⟨⟨r,hr⟩,htr⟩ hb

/-- The overlap coefficient without an orientation flag. -/
def bendCoefficient (τ : k) (x y : Option A) : k := if x.isNone && y.isNone then τ else 1

private theorem left_overlay {x y t : Option A} (h : out x y t)
    (H : (Fintype.card A : k) * τ^2 = 1) :
    IL χ (τ := τ) (eval_channel x) (unitL y) ≫d R χ h (bend_channel h) =
      bendCoefficient τ x y • ident χ y := by
  classical
  by_cases hb : x.isSome ∨ y.isSome
  · have hm : (dualLabel x).isSome ∨ x.isSome ∨ y.isSome := .inr hb
    rw [mono_row χ (eval_channel x) (unitL y) h (bend_channel h) hm, map_smul, same_left]
    congr 1
    cases x <;> cases y <;> cases t <;>
      simp_all [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel,
        ChannelKernels.forward, VertexGauge.RawCoefficients.entry,
        VertexGauge.RawCoefficients.normalized, VertexGauge.RawCoefficients.admissible,
        VertexGauge.RawCoefficients.scalar, bendCoefficient, mul_assoc, mul_left_comm, mul_comm]
  · cases x <;> cases y <;> simp_all only [Option.isSome_some, Bool.true_eq, or_true,
      true_or, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true]
    cases t with
    | none => simp [out, outputs, FusionRules.simple] at h
    | some a =>
      have H' := ThreeRedTrees.overlap_left_right J χ H a (1 : A)
      simp only [TYBicharacter.fourier_apply, TYBicharacter.value_one_left, inv_one, mul_one] at H'
      have hr : R χ (τ := τ) h (bend_channel h) = ThreeRedTrees.PR D a := by
        simp only [R, projection, ident, tensorQ_ofRaw, compQ_ofRaw]; rfl
      rw [hr]
      exact H'

private theorem right_overlay {x y t : Option A} (h : out x y t) :
    IR χ (τ := τ) (coeval_channel y) (unitR x) ≫d L χ h (bendRight_channel h) =
      bendCoefficient τ x y • ident χ x := by
  classical
  by_cases hb : x.isSome ∨ y.isSome
  · have hm : x.isSome ∨ y.isSome ∨ (dualLabel y).isSome := hb.elim Or.inl (fun h => .inr (.inl h))
    have he := mono_row χ (τ := τ) h (bendRight_channel h) (coeval_channel y) (unitR x) hm
    have one : ChannelKernels.forward χ τ x y (dualLabel y) x t e = 1 := by
      clear he hm
      cases x <;> cases y <;> cases t <;>
        simp_all [out, outputs, FusionRules.simple, GroupIdeal.whole, dualLabel,
          ChannelKernels.forward, VertexGauge.RawCoefficients.entry,
          VertexGauge.RawCoefficients.normalized, VertexGauge.RawCoefficients.admissible,
          VertexGauge.RawCoefficients.scalar, mul_assoc, mul_left_comm, mul_comm]
    rw [one, one_smul] at he
    rw [← he, same_right]
    cases x <;> cases y <;> simp_all [bendCoefficient]
  · cases x <;> cases y <;> simp_all only [Option.isSome_some, Bool.true_eq, or_true,
      true_or, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, or_self, not_false_eq_true]
    cases t with
    | none => simp [out, outputs, FusionRules.simple] at h
    | some a =>
      have H' := ThreeRedTrees.overlap_right_left J χ (τ := τ) a (1 : A)
      rw [TYBicharacter.inverseFourier, χ.value_symm a 1, χ.value_one_left, mul_one] at H'
      have hl : L χ (τ := τ) h (bendRight_channel h) = ThreeRedTrees.PL D a := by
        simp only [L, projection, ident, tensorQ_ofRaw, compQ_ofRaw]; rfl
      rw [hl]
      exact H'

/-- In the multiplicity-one presentation a map from a simple into a binary
word is determined by its component at that same simple. -/
private theorem result_of_component {x y t : Option A} (h : out x y t)
    (H : (Fintype.card A : k) * τ^2 = 1)
    (f : Hom D (.one t) ((Word.one x).append (.one y))) (c : k)
    (hc : compQ D f (projection χ h) = c • ident χ t) :
    f = c • splitting χ h := by
  classical
  have off (o : outputs J x y) (ho : t ≠ o.val) :
      compQ D f (ofRaw D (.proj x y o)) = 0 := by
    let b := fixedTreeBasis J χ τ H (.one t) (.one o.val)
    apply b.repr.injective
    ext i
    rcases i with ⟨r, i, j⟩
    change FusionProjection J (.of t) r at i
    change FusionProjection J (.of o.val) r at j
    cases i
    cases j
    exact (ho rfl).elim
  have hf := congrArg (compQ D f) (vertex_complete D x y)
  rw [map_sum, compQ_id_right] at hf
  simp_rw [← compQ_assoc] at hf
  rw [← hf, Finset.sum_eq_single (⟨t,h⟩ : outputs J x y)]
  · change compQ D (compQ D f (projection χ h)) (splitting χ h) = _
    rw [hc, map_smul, LinearMap.smul_apply, compQ_id_left]
  · intro o _ ho
    rw [off o (fun hh => ho (Subtype.ext hh.symm))]
    simp
  · simp

/-- The diagram (L(p)) before the orientation flag. -/
def leftCupRaw {x y t : Option A} (h : out x y t) :=
  IL χ (τ := τ) (eval_channel x) (unitL y) ≫d (ident χ (dualLabel x) ⊗d projection χ h)

/-- The diagram (R(p)) with the ordinary right-hand cup. -/
def rightCupRaw {x y t : Option A} (h : out x y t) :=
  IR χ (τ := τ) (coeval_channel y) (unitR x) ≫d (projection χ h ⊗d ident χ (dualLabel y))

theorem leftCupRaw_eq {x y t : Option A} (h : out x y t)
    (H : (Fintype.card A : k) * τ^2 = 1) :
    leftCupRaw χ (τ := τ) h = bendCoefficient τ x y • splitting χ (bend_channel h) := by
  apply result_of_component χ (bend_channel h) H
  unfold leftCupRaw
  rw [compQ_assoc]
  exact left_overlay χ h H

theorem rightCupRaw_eq {x y t : Option A} (h : out x y t)
    (H : (Fintype.card A : k) * τ^2 = 1) :
    rightCupRaw χ (τ := τ) h = bendCoefficient τ x y • splitting χ (bendRight_channel h) := by
  apply result_of_component χ (bendRight_channel h) H
  unfold rightCupRaw
  rw [compQ_assoc]
  exact right_overlay χ h

end
end TYSemigroups.Diagram.VertexSlides
