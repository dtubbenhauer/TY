import TYSemigroups.AdjoinedUnitCategory
import TYSemigroups.TYDiagramFusionModel
import TYSemigroups.TYModelKernels
import TYSemigroups.Example5E4
import TYSemigroups.BlackGaugeMonoidal

/-! # The three-element monoid grading in Example 5B.9 -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.Examples.IdempotentGrading
open Diagram Diagram.ErasedWord
open scoped AdjoinedUnit

/-- The three simple labels. The object `e` is the proper ideal identity. -/
inductive M₃ | unit | e | m deriving DecidableEq, Fintype

namespace M₃
private def product : M₃ → M₃ → M₃
  | unit, a => a
  | a, unit => a
  | e, e => e
  | e, m => m
  | m, e => m
  | m, m => e

instance : Monoid M₃ where
  one := unit
  mul := product
  one_mul := by rintro ⟨⟩ <;> rfl
  mul_one := by rintro ⟨⟩ <;> rfl
  mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl

theorem multiplication : e*e = e ∧ e*m = m ∧ m*e = m ∧ m*m = e := by decide

/-- The grading assigns the genuine empty boundary to the global unit and
the two distinct surviving strands to `e` and `m`. -/
def label : M₃ ≃ Option Example5E4.S where
  toFun
    | unit => some 1
    | e => some Example5E4.e
    | m => none
  invFun
    | some none => unit
    | some (some _) => e
    | none => m
  left_inv := by rintro ⟨⟩ <;> rfl
  right_inv := by rintro (_|(_|⟨⟩)) <;> rfl

theorem aut_eq_refl (f : M₃ ≃* M₃) : f = MulEquiv.refl M₃ := by
  have h1 : f unit = unit := map_one f
  have he : f e = e := by
    cases h : f e with
    | unit => exact (show e ≠ unit by decide) (f.injective (h.trans h1.symm)) |>.elim
    | m =>
      have eq := f.map_mul e e
      change f e = f e * f e at eq
      rw [h] at eq
      contradiction
    | e => rfl
  ext a
  cases a with
  | unit => exact h1
  | e => exact he
  | m =>
    cases h : f m with
    | unit => exact (show m ≠ unit by decide) (f.injective (h.trans h1.symm)) |>.elim
    | e => exact (show m ≠ e by decide) (f.injective (h.trans he.symm)) |>.elim
    | m => rfl
end M₃

noncomputable section
local notation "J" => Example5E4.groupIdeal
variable {k : Type*} [Field k] (χ : TYBicharacter Example5E4.A k) {τ : k}
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "B" => simpleSum J χ (τ:=τ)
theorem singletonNormalization (hτ : τ^2 = 1) : (Fintype.card Example5E4.A : k) * τ^2 = 1 := by
  simpa [Example5E4.A] using hτ
section Normalized
variable [hn : Fact ((Fintype.card Example5E4.A : k) * τ^2 = 1)]
local instance : MonoidalCategory C := additiveMonoidalCategory J χ hn.out

private theorem unique_output (x y : M₃) :
    outputs J (M₃.label x) (M₃.label y) = {M₃.label (x*y)} := by
  classical
  cases x <;> cases y <;>
    simp [M₃.label, outputs, FusionRules.simple, Example5E4.groupIdeal, Example5E4.e,
      AdjoinedUnit.ideal] <;> rfl

/-- The multiplication isomorphism is the projection of the unique fusion
vertex. Its inverse is the splitting vertex in the same channel. -/
def productIso (x y : M₃) : B (M₃.label x) ⊗ B (M₃.label y) ≅ B (M₃.label (x*y)) := by
  classical
  let o : outputs J (M₃.label x) (M₃.label y) :=
    ⟨M₃.label (x*y), by rw [unique_output]; exact Finset.mem_singleton_self _⟩
  haveI : Subsingleton (outputs J (M₃.label x) (M₃.label y)) := by
    rw [unique_output]; infer_instance
  exact ⟨simpleFusionP J χ _ _ o, simpleFusionI J χ _ _ o,
    by simpa only [Fintype.sum_subsingleton _ o] using
         simpleFusion_complete J χ (τ:=τ) (M₃.label x) (M₃.label y),
    simpleFusion_cancel J χ _ _ o⟩

include hn in
private theorem labels {x y : Option Example5E4.S} (i : B x ≅ B y) : x=y := by
  by_contra ne
  have hz := AdjoinedUnit.distinct_hom_zero χ hn.out ne i.hom
  have hid : 𝟙 (B x) = 0 := by simpa [hz] using i.hom_inv_id.symm
  have z := congrArg (fun f : B x ⟶ B x => f PUnit.unit PUnit.unit) hid
  change (𝟙 (B x)) PUnit.unit PUnit.unit = 0 at z
  rw [Mat_.id_apply_self] at z
  change ofRaw D (Raw.id (rep (strand x))) = 0 at z
  rw [rep_strand] at z
  exact strand_identity_ne_zero J χ τ hn.out x z

local instance simpleLabel (t : M₃) : Simple (B (M₃.label t)) := by
  apply (simple_iff_unique_strand J χ hn.out _).2
  exact ⟨M₃.label t, ⟨Iso.refl _⟩, fun _ ⟨i⟩ => (labels χ i).symm⟩

local instance : MonoidalPreadditive C := additiveMonoidalPreadditive J χ hn.out
local instance : MonoidalLinear k C := additiveMonoidalLinear J χ hn.out

include hn in
/-- The diagram category of the idempotent two-element monoid and its
one-channel TY datum is a monoid-graded category for a normalized cocycle
on the three-element monoid. The assertion concerns the category of finite
sums of the actual reduced diagrams. -/
private theorem equivalentGradedOfNorm [IsAlgClosed k] :
    ∃ (ω : BlackCocycle.Cocycle M₃ kˣ) (hn : BlackCocycle.Normalized ω.val),
      letI := BlackGraded.monoidal ω.val ω.property hn
      ∃ E : BlackGraded.Space M₃ k ≌ C, E.functor.Additive ∧ E.functor.Linear k ∧
        Nonempty E.functor.CoreMonoidal := by
  let E := evaluationEquivalence J χ τ hn.out
  let F := E.functor
  letI : HasEqualizers (ChannelFamily.{0} (Option Example5E4.S) k) := Preadditive.hasEqualizers_of_hasKernels
  letI := Adjunction.hasLimitsOfShape_of_equivalence («J» := WalkingParallelPair) E.functor
  letI : (∀ t : M₃, FiniteDimensional k (B (M₃.label t) ⟶ B (M₃.label t))) := fun t => by
    let X := B (M₃.label t)
    letI : FiniteDimensional k (F.obj X ⟶ F.obj X) := inferInstanceAs
      (FiniteDimensional k (∀ a : Option Example5E4.S,
        ((F.obj X).index a → k) →ₗ[k] ((F.obj X).index a → k)))
    exact Module.Finite.of_injective (F.mapLinearMap k) F.map_injective
  apply BlackAssociator.exists_monoidal_equivalence (fun a : M₃ => B (M₃.label a))
    (productIso χ) (fun i => M₃.label.injective (labels χ i))
  intro Y
  obtain ⟨n,f,⟨i⟩⟩ := exists_simple_biproduct J χ hn.out Y
  exact ⟨n,fun j => M₃.label.symm (f j),⟨(biproduct.mapIso (fun j =>
    eqToIso (congrArg (fun x => B x) (M₃.label.apply_symm_apply (f j))))) ≪≫ i.symm⟩⟩

end Normalized

/-- Recognition uses exactly the single-channel normalization in v1. -/
theorem equivalentGraded [IsAlgClosed k] (hτ : τ^2 = 1) :
    letI := additiveMonoidalCategory J χ (singletonNormalization hτ)
    ∃ (ω : BlackCocycle.Cocycle M₃ kˣ) (hn : BlackCocycle.Normalized ω.val),
      letI := BlackGraded.monoidal ω.val ω.property hn
      ∃ E : BlackGraded.Space M₃ k ≌ C, E.functor.Additive ∧ E.functor.Linear k ∧
        Nonempty E.functor.CoreMonoidal := by
  letI : Fact ((Fintype.card Example5E4.A : k)*τ^2=1) := ⟨singletonNormalization hτ⟩
  exact equivalentGradedOfNorm χ

/-- Even when arbitrary permutations of simples are allowed, equivalence
of the twisted graded models is precisely equality in H³(M₃,kˣ).
The two monoidal structures on the same underlying category are specified
explicitly in the type of the tensor comparison. -/
theorem gradedEquivalence_iff_class_eq
    (ω η : BlackCocycle.Cocycle M₃ kˣ)
    (hω : BlackCocycle.Normalized ω.val) (hη : BlackCocycle.Normalized η.val) :
    (∃ E : BlackGraded.Space M₃ k ≌ BlackGraded.Space M₃ k,
      E.functor.Additive ∧ E.functor.Linear k ∧
      Nonempty (@Functor.CoreMonoidal _ _ (BlackGraded.monoidal ω.val ω.property hω)
        _ _ (BlackGraded.monoidal η.val η.property hη) E.functor)) ↔
    BlackCocycle.classOf M₃ kˣ ω = BlackCocycle.classOf M₃ kˣ η := by
  rw [BlackGraded.Gauge.gradedMonoidalEquivalence_iff]
  constructor
  · rintro ⟨f,h⟩
    rw [M₃.aut_eq_refl f] at h
    exact h.symm
  · intro h
    exact ⟨MulEquiv.refl _, h.symm⟩

end
end TYSemigroups.Examples.IdempotentGrading
