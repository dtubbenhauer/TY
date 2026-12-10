import TYSemigroups.BlackWeightedEquivalence
import TYSemigroups.BlackGaugeOnSums
import TYSemigroups.ThreeRedAssociatorExtraction
import TYSemigroups.FourStrandPairExample
import TYSemigroups.RedWeightedBlockTrace
import TYSemigroups.CategoricalTYNecessity
import TYSemigroups.BlackReducedInclusion
import TYSemigroups.TYRigidity
import TYSemigroups.TYEquivalenceLabels
import TYSemigroups.UnitalCategoricalFourier
import SocleChecks

/-! A separate Lake client using the positive diagram quotient, gauge
classification, associator extraction, and closure of a signed tree word. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TYSemigroups
namespace RecognitionClient

section Gauge
variable {S T k : Type*} [Semigroup S] [Semigroup T] [Field k]
open BlackGraded

/-- Recover a finite sum of actual weighted nonempty words representing any graded object. -/
theorem exists_diagram_realization (ω : S → S → S → kˣ) (h : BlackCocycle.IsCocycle ω)
    (Y : Space S k) : ∃ U, Nonempty
      ((BlackPresentation.Weighted.positivePresentationEquivalence ω h).underlying.functor.obj U ≅ Y) := by
  let E := (BlackPresentation.Weighted.positivePresentationEquivalence ω h).underlying
  exact ⟨E.inverse.obj Y, ⟨E.counitIso.app Y⟩⟩

/-- Two inequivalent restricted cocycle classes obstruct an equivalence on
the whole graded additive categories with that choice of labels. -/
theorem obstructs_labelled_equivalence (ω : BlackCocycle.Cocycle S kˣ)
    (η : BlackCocycle.Cocycle T kˣ) (f : S ≃* T)
    (h : BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) ≠ BlackCocycle.classOf S kˣ ω) :
    ¬ ∃ K : Semigroupal.Equivalence (semigroupal ω.val ω.property) (semigroupal η.val η.property),
      K.underlying.functor.Additive ∧ K.underlying.functor.Linear k ∧
      ∀ a : S, Nonempty (K.underlying.functor.obj (Gauge.single a) ≅ Gauge.single (f a)) :=
  fun e => h ((Gauge.gradedEquivalence_with_labels_iff f).mp e)

end Gauge
section Associator
variable {C k A : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Field k] [IsAlgClosed k] [Linear k C] [HasKernels C] [Fintype A] [DecidableEq A]
    {m : C} [Simple m] [FiniteDimensional k (m ⟶ m)] {X : A → C}

/-- The columns of the actual associator admit a two-sided inverse extracted
from the reverse reassociation between the same chosen splitting trees. -/
theorem inverse_reassociates (s : Splitting (m ⊗ m) X)
    (l : ∀ a, X a ⊗ m ≅ m) (r : ∀ a, m ⊗ X a ≅ m) :
    ThreeRedExtraction.inverseAssociatorMatrix (k := k) s l r *
      ThreeRedExtraction.associatorMatrix s l r = 1 :=
  (ThreeRedExtraction.associatorMatrix_inverse (k := k) s l r).2

end Associator
section Closure
open Diagram RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ

/-- Closing the three projectors of (6E.5) gives one half for each pivot,
also when the ideal is proper. -/
theorem half_trace (T : OrderTwoData χ) (ρ : Pivotal.Sign k) :
    RedPowerTrace.scalar I χ ρ _ (e D 2 0 1 * e D 2 1 T.g * e D 2 2 1) = (2 : k)⁻¹ :=
  FourStrandBlock.orderTwo_projector_word_trace I χ T ρ

/-- Closing a six-strand central projector gives four in order two. -/
theorem six_closed (T : OrderTwoData χ) (ρ : Pivotal.Sign k) (t : A) :
    RedPowerTrace.scalar I χ ρ _ (rootProjector D χ 2 t) = (4 : k) := by
  rw [RedPowerTrace.scalar_rootProjector, T.card_eq_two]
  norm_num

end Closure
section BlackSubcalculus
open Diagram BlackStrands
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

/-- For a proper ideal the global unit disappears from a reduced boundary
whereas its local identity survives as a black strand. -/
theorem distinct_units_survive_erasure (h : I.localUnit ≠ 1) :
    ((reducedInclusion I χ (τ:=τ)).obj (BlackPresentation.Reduced.strand (1 : S))).word = [] ∧
    ((reducedInclusion I χ (τ:=τ)).obj (BlackPresentation.Reduced.strand I.localUnit)).word =
      [⟨some I.localUnit, fun e => h (Option.some.inj e)⟩] := by
  refine ⟨?_,reducedInclusion_nonunit I χ _ h⟩
  simp [reducedInclusion_obj,BlackPresentation.Reduced.strand]

end BlackSubcalculus
section CategoricalNecessity
variable {A C k : Type*} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (v : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
    (L : ∀ a : A, X (some a) ⊗ X none ≅ X none)
    (R : ∀ a : A, X none ⊗ X (some a) ≅ X none)
    (sq : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
local notation "F" => TYChannels.raw (k:=k) X v L R sq labels

/-- Four red inputs insert every actual intermediate black channel. The final
column is `e`, the penultimate output on the other side is `j`. -/
theorem four_red_channel_sum (e j t : A) :
    (∑ h : A, (F).entry none none none none (some h) (some j) *
      (F).entry none (some h) none (some t) none none *
      (F).entry none none none none (some e) (some h)) =
      (F).entry none none (some j) (some t) (some e) none *
      (F).entry (some e) none none (some t) none (some j) :=
  TYChannels.raw_component (k:=k) X v L R sq labels none none none none
    (some e) none (some j) none (some t)

include X v L R sq labels in
/-- In characteristic p dividing the ideal order, the proposed categorical
fusion splittings cannot all exist. -/
theorem characteristic_exclusion (p : ℕ) [CharP k p] : ¬ p ∣ Fintype.card A :=
  fun hd => (TYChannels.comm_and_order (k:=k) X v L R sq labels).2
    ((CharP.cast_eq_zero_iff k p _).2 hd)

end CategoricalNecessity

section Realizations
open TYChannels
variable {A B k : Type} [CommGroup A] [Group B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]

/-- When the group order is invertible there is a categorical realization with duals. -/
theorem exists_rigid_realization (h : (Fintype.card A : k) ≠ 0) :
    ∃ M : Realization.{1,0} A k, Nonempty (RigidCategory M.C) := by
  obtain ⟨M⟩ := (Realization.nonempty_iff (A:=A) (k:=k)).2 ⟨mul_comm,h⟩
  exact ⟨M,⟨M.automaticRigid⟩⟩

/-- In bases compatible with the actual unitors, the three-red entry from
source `a` to target `b` is the corresponding inverse-character Fourier entry. -/
theorem exists_unital_fourier_entry (M : Realization A k) (a b : A) :
    ∃ (v : ∀ a b : A, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
      (L : ∀ a : A, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
      (R : ∀ a : A, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
      (sq : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a))
      (B' : TYBicharacter A k) (τ : k),
      BlackAssociator.UnitVertices (fun a => M.strand (some a)) (M.strand none) v L R M.unit ∧
      (Fintype.card A : k) * τ ^ 2 = 1 ∧
      (raw (k:=k) M.strand v L R sq M.labels).T b a = τ * B'.value b⁻¹ a := by
  obtain ⟨v,L,R,sq,Q,τ,un,hn,eq⟩ :=
    exists_unital_categorical_fourier_data (k:=k) M.strand M.blackBlack M.blackRed M.redBlack
      M.redSquare M.labels M.unit
  exact ⟨v,L,R,sq,Q,τ,un,hn,congrArg (fun f => VertexGauge.RawCoefficients.T f b a) eq⟩

omit [IsAlgClosed k] in
/-- A monoidal equivalence carries the black strand labelled `a*b⁻¹` to
the strand labelled by the quotient of the images, and carries red to red. -/
theorem preserves_red_and_quotients [Nontrivial A] (M : Realization A k) (N : Realization B k)
    (E : M.C ≌ N.C) [E.functor.Additive] [E.functor.Monoidal] (a b : A) :
    Realization.labelMap M N E none = none ∧ Nonempty
      (E.functor.obj (M.strand (some (a*b⁻¹))) ≅ N.strand
        (some (Realization.blackGroupEquiv M N E a * (Realization.blackGroupEquiv M N E b)⁻¹))) := by
  refine ⟨Realization.labelMap_red M N E, ?_⟩
  rw [← map_inv, ← map_mul]
  exact ⟨Realization.blackIso M N E (a*b⁻¹)⟩

end Realizations
end RecognitionClient
