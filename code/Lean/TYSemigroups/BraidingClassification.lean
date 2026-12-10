import TYSemigroups.BraidingParameters
import TYSemigroups.BraidingTransport
import TYSemigroups.WholeGroupIdeal

/-! Theorem 8B.5 for the actual additive diagram category, in the fixed
normal gauge. All positive-word statements allow a nonunital semigroup. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "T" => channelSemigroupal I χ H
local notation "D" => additiveSemigroupal (globalRelations I χ τ)
local notation "E" => treeBasisSemigroupalEquivalence I χ H

noncomputable def coordinates (c : (T).Crossing) : Coefficients A S k :=
  Coefficients.ofWeights I (crossingWeights I c)

private theorem rebuild (c : (T).Crossing) (hc : ∀ s t : S, s*t=t*s) :
    weightedCrossing I hc ((coordinates I χ H c).weights I) = c := by
  rw [show (coordinates I χ H c).weights I = crossingWeights I c from
    (Coefficients.weightsEquiv I).apply_symm_apply _]
  exact (crossingEquiv I hc).symm_apply_apply c

private theorem opposite (hc : ∀ s t : S, s*t=t*s) (d : Coefficients A S k) :
    (weightedCrossing (χ := χ) (H := H) I hc (d.weights I)).reverse =
      weightedCrossing I hc (d.reverse.weights I) := by
  apply Semigroupal.Crossing.ext
  funext X Y
  apply Iso.ext
  rw [d.reverse_weights I hc]
  rfl

theorem coordinate_rows (c : (T).Braiding) :
    let d := coordinates I χ H c.toCrossing
    d.Rows I χ (τ := τ) ∧ d.reverse.Rows I χ (τ := τ) := by
  let d := coordinates I χ H c.toCrossing
  let hc := commutative_of_crossing I c.toCrossing
  have h := rebuild I χ H c.toCrossing hc
  constructor
  · apply (d.vertexHexagon_iff I χ hc).mp
    exact (weighted_hexagon_iff I χ H hc _).mp (h ▸ c.hexagon)
  · apply (d.reverse.vertexHexagon_iff I χ hc).mp
    apply (weighted_hexagon_iff I χ H hc _).mp
    rw [← opposite I χ H hc d, h]
    exact c.reverse_hexagon

/-- Extraction reads q from the red–black absorption at each ideal label
and β from the local identity channel of the red–red crossing. -/
noncomputable def channelParameters (c : (T).Braiding) : χ.BraidingParameters τ :=
  (coordinates I χ H c.toCrossing).extract I χ H (coordinate_rows I χ H c).1

theorem channel_exponent_two (c : (T).Braiding) (a : A) : a*a=1 :=
  (coordinates I χ H c.toCrossing).exponent_two I χ (coordinate_rows I χ H c).1
    (coordinate_rows I χ H c).2 a

theorem channel_coefficients (c : (T).Braiding) :
    coordinates I χ H c.toCrossing = normalCoefficients I χ (channelParameters I χ H c) :=
  (normal_extract I χ _ H (coordinate_rows I χ H c).1 (coordinate_rows I χ H c).2).symm

noncomputable def channelBraiding (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1)
    (p : χ.BraidingParameters τ) : (T).Braiding where
  toCrossing := weightedCrossing I hc ((normalCoefficients I χ p).weights I)
  hexagon := (weighted_hexagon_iff I χ H hc _).mpr
    (((normalCoefficients I χ p).vertexHexagon_iff I χ hc).mpr (normal_rows I χ p ha H))
  reverse_hexagon := by
    rw [opposite, normal_reverse I χ p ha H]
    apply (weighted_hexagon_iff I χ H hc _).mpr
    exact ((Coefficients.vertexHexagon_iff _ _ _ hc).mpr (normal_rows I χ _ ha H))

theorem coordinates_construct (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1)
    (p : χ.BraidingParameters τ) :
    coordinates I χ H (channelBraiding I χ H hc ha p).toCrossing = normalCoefficients I χ p := by
  change Coefficients.ofWeights I (crossingWeights I (weightedCrossing (χ := χ) (H := H) I hc _)) = _
  rw [show crossingWeights I (weightedCrossing (χ := χ) (H := H) I hc ((normalCoefficients I χ p).weights I)) =
    (normalCoefficients I χ p).weights I from (crossingEquiv I hc).apply_symm_apply _]
  exact (Coefficients.weightsEquiv (k := k) I).symm_apply_apply (normalCoefficients I χ p)

noncomputable def channelBraidingEquiv (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    (T).Braiding ≃ χ.BraidingParameters τ where
  toFun := channelParameters I χ H
  invFun := channelBraiding I χ H hc ha
  left_inv c := by
    apply Semigroupal.Braiding.ext
    apply congrArg Semigroupal.Crossing.app
    change weightedCrossing I hc ((normalCoefficients I χ _).weights I) = c.toCrossing
    rw [← channel_coefficients I χ H c]
    exact rebuild I χ H _ hc
  right_inv p := by
    have eq := coordinates_construct I χ H hc ha p
    apply TYBicharacter.BraidingParameters.ext
    · funext a
      change (coordinates I χ H _).right (I.incl a) = _
      rw [eq]
      simp [normalCoefficients, I.retraction_incl]
    · change (coordinates I χ H _).red 1 = _
      rw [eq]
      simp [normalCoefficients, p.toRefinement.q_one]

/-- The normal-gauge classification on finite sums of presented diagram
words. The target consists of solutions in the specified ground field. -/
noncomputable def diagramBraidingEquiv (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    (D).Braiding ≃ χ.BraidingParameters τ :=
  (E).braidingEquiv.symm.trans (channelBraidingEquiv I χ H hc ha)

include H in
/-- The ground-field existence criterion, including the necessity of both
semigroup conditions for an arbitrary categorical braiding. -/
theorem diagramBraiding_nonempty_iff :
    Nonempty (D).Braiding ↔ (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) ∧ Nonempty (χ.BraidingParameters τ) := by
  constructor
  · rintro ⟨c⟩
    let b := (E).braidingEquiv.symm c
    exact ⟨commutative_of_crossing I b.toCrossing, channel_exponent_two I χ H b, ⟨channelParameters I χ H b⟩⟩
  · rintro ⟨hc, ha, ⟨p⟩⟩
    exact ⟨(diagramBraidingEquiv I χ H hc ha).symm p⟩

/-- Coefficients of an arbitrary crossing of finite sums, evaluated under
Theorem 5D.3 on single fusion vertices. -/
noncomputable def diagramCoefficients (c : (D).Braiding) : Coefficients A S k :=
  coordinates I χ H ((E).braidingEquiv.symm c).toCrossing

theorem diagram_coefficients (c : (D).Braiding) (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    diagramCoefficients I χ H c = normalCoefficients I χ (diagramBraidingEquiv I χ H hc ha c) :=
  channel_coefficients I χ H _

/-- Restrict a crossing to the group-ideal labels. Equality on all four
types of local vertices characterizes this map (see restriction_coefficients). -/
noncomputable def restrictionEquiv (hc : ∀ s t : S, s*t=t*s) :
    (D).Braiding ≃ (additiveSemigroupal (globalRelations (GroupIdeal.whole A) χ τ)).Braiding := by
  classical
  by_cases ha : ∀ a : A, a*a=1
  · exact (diagramBraidingEquiv I χ H hc ha).trans
      (diagramBraidingEquiv (GroupIdeal.whole A) χ H mul_comm ha).symm
  · letI : IsEmpty (D).Braiding := ⟨fun b => ha ((diagramBraiding_nonempty_iff I χ H).mp ⟨b⟩).2.1⟩
    letI : IsEmpty (additiveSemigroupal (globalRelations (GroupIdeal.whole A) χ τ)).Braiding :=
      ⟨fun b => ha ((diagramBraiding_nonempty_iff _ χ H).mp ⟨b⟩).2.1⟩
    exact Equiv.equivOfIsEmpty _ _

theorem restriction_coefficients (hc : ∀ s t : S, s*t=t*s) (c : (D).Braiding) :
    let d := diagramCoefficients I χ H c
    let b := diagramCoefficients (GroupIdeal.whole A) χ H (restrictionEquiv I χ H hc c)
    (∀ a v, b.black a v = d.black (I.incl a) (I.incl v)) ∧
    (∀ a, b.left a = d.left (I.incl a)) ∧ (∀ a, b.right a = d.right (I.incl a)) ∧ b.red = d.red := by
  classical
  have ha := ((diagramBraiding_nonempty_iff I χ H).mp ⟨c⟩).2.1
  have localRet (a : A) : (GroupIdeal.whole A).retraction a = a :=
    (GroupIdeal.whole A).retraction_incl a
  dsimp only
  rw [diagram_coefficients I χ H c hc ha, diagram_coefficients _ χ H _ mul_comm ha]
  simp [restrictionEquiv, ha, normalCoefficients, localRet, I.retraction_incl]

end TYSemigroups.Diagram.Braiding
