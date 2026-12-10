import TYSemigroups.Examples.IsingPhaseTable
import TYSemigroups.BraidingOneChannel
import TYSemigroups.ReducedBalancing
import TYSemigroups.TYDiagramFusionModel
import Mathlib.Algebra.Group.PUnit

/-! Example 8D.9. The unique fusion vertex identifies two red strands with
the tensor unit. For the negative normalization the positive crossing has
scalar ±i, its square is −id, and the canonical twist has the same scalar. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Examples.SingletonComplexTwists
open Diagram Diagram.Braiding Diagram.ErasedWord
open IsingPhaseTable (Polarity sign)
noncomputable section

abbrev Label := PUnit.{1}
abbrev J := GroupIdeal.whole Label

def form : TYBicharacter Label ℂ where
  pairing := 1
  symmetric _ _ := rfl
  nondegenerate _ h := False.elim (h (Subsingleton.elim _ _))

def tau (ν : Polarity) : ℂ := (sign ν).val

theorem normalized (ν : Polarity) : (Fintype.card Label : ℂ) * (tau ν)^2 = 1 := by
  simpa [tau] using Pivotal.val_sq (sign ν)

local instance normalizedFact (ν : Polarity) : Fact ((Fintype.card Label : ℂ) * (tau ν)^2 = 1) :=
  ⟨normalized ν⟩

abbrev diagrams (ν : Polarity) := globalRelations J form (tau ν)

theorem fourier_entry (ν : Polarity) : form.fourier (tau ν) 1 1 = tau ν := by
  rw [TYBicharacter.fourier_apply, form.value_one_left, inv_one, mul_one]

def principal : Polarity → ℂˣ
  | .plus => 1
  | .minus => Units.mk0 Complex.I Complex.I_ne_zero

def beta (ν : Polarity) (ε : Pivotal.Sign ℂ) : ℂˣ := ε.val * principal ν

theorem beta_sq (ν : Polarity) (ε : Pivotal.Sign ℂ) : (beta ν ε : ℂ)^2 = tau ν := by
  rw [beta, Units.val_mul, mul_pow, Pivotal.val_sq, one_mul]
  cases ν <;> simp [tau, sign, principal, Pivotal.plusSign, Pivotal.minusSign]

def parameters (ν : Polarity) (ε : Pivotal.Sign ℂ) : form.BraidingParameters (tau ν) :=
  (TYBicharacter.singletonParametersEquiv form (tau ν)).symm ⟨beta ν ε, beta_sq ν ε⟩

def braiding (ν : Polarity) (ε : Pivotal.Sign ℂ) : (additiveSemigroupal (diagrams ν)).Braiding :=
  (diagramBraidingEquiv J form (normalized ν) mul_comm (fun _ => Subsingleton.elim _ _)).symm
    (parameters ν ε)

theorem recovered (ν : Polarity) (ε : Pivotal.Sign ℂ) :
    parametersOfDiagram J form (normalized ν) (braiding ν ε) = parameters ν ε :=
  (diagramBraidingEquiv J form (normalized ν) mul_comm (fun _ => Subsingleton.elim _ _)).apply_symm_apply _

theorem crossing (ν : Polarity) (ε : Pivotal.Sign ℂ) :
    redCrossing J form (braiding ν ε) = (beta ν ε : ℂ) • (1 : RedSites.B (diagrams ν) 0) := by
  rw [redCrossing_eq_sum J form (normalized ν), recovered, Fintype.sum_subsingleton _ 1,
    (parameters ν ε).toRefinement.q_one, Units.val_one, div_one]
  have h := ThreeRedTrees.binary_complete (diagrams ν)
  rw [Fintype.sum_subsingleton _ 1] at h
  exact congrArg (fun z : RedSites.B (diagrams ν) 0 => (beta ν ε : ℂ) • z) h

theorem crossing_sq_minus (ε : Pivotal.Sign ℂ) :
    (redCrossing J form (braiding .minus ε))^2 = -1 := by
  rw [crossing, sq, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, ← sq, beta_sq]
  simp [tau, sign, Pivotal.minusSign]

theorem canonical_sign (ν : Polarity) : sign ν = Pivotal.positiveSign (normalized ν) := by
  apply (Pivotal.redDimension_positive_iff (normalized ν) _).mp
  cases ν <;> simp [Pivotal.redDimension, tau, sign, Pivotal.plusSign, Pivotal.minusSign]

abbrev Category (ν : Polarity) := Mat_ (ErasedWord.Object (diagrams ν))
attribute [local instance] Braiding.reducedMonoidal

def reducedBraiding (ν : Polarity) (ε : Pivotal.Sign ℂ) : BraidedCategory (Category ν) :=
  (reducedBraidingEquiv J form (τ := tau ν) mul_comm (fun _ => Subsingleton.elim _ _)).symm
    (parameters ν ε)

theorem reduced_recovered (ν : Polarity) (ε : Pivotal.Sign ℂ) :
    reducedBalanceParameters J form (reducedBraiding ν ε) = parameters ν ε :=
  (reducedBraidingEquiv J form (τ := tau ν) mul_comm (fun _ => Subsingleton.elim _ _)).apply_symm_apply _

/-- These are all braidings on sums of reduced words: ±1 for τ=1 and
±i for τ=−1. -/
theorem reduced_braiding_cases (ν : Polarity) (c : BraidedCategory (Category ν)) :
    ∃ ε, c = reducedBraiding ν ε := by
  let E := reducedBraidingEquiv J form (τ := tau ν) mul_comm (fun _ => Subsingleton.elim _ _)
  let Q := TYBicharacter.singletonParametersEquiv form (tau ν)
  have hp : (principal ν : ℂ)^2 = tau ν := by
    simpa [beta, Pivotal.plusSign] using beta_sq ν (Pivotal.plusSign ℂ)
  have h : ((E c).β : ℂ)^2 = (principal ν : ℂ)^2 := (Q (E c)).2.trans hp.symm
  obtain ⟨ε, hε⟩ : ∃ ε : Pivotal.Sign ℂ, (E c).β = beta ν ε := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨Pivotal.plusSign ℂ, Units.ext (by simpa [beta, Pivotal.plusSign] using h)⟩
    · exact ⟨Pivotal.minusSign ℂ, Units.ext (by simpa [beta, Pivotal.minusSign] using h)⟩
  refine ⟨ε, E.injective ?_⟩
  change E c = E (E.symm (parameters ν ε))
  rw [Equiv.apply_symm_apply]
  exact Q.injective (Subtype.ext hε)

def twist (ν : Polarity) (ε : Pivotal.Sign ℂ) : ReducedBalance J form (reducedBraiding ν ε) :=
  (reducedBalanceEquiv J form (reducedBraiding ν ε)).symm (Pivotal.positiveSign (normalized ν))

/-- θₘ=β for the empty-word monoidal category, for both choices of β. -/
theorem canonical_twist (ν : Polarity) (ε : Pivotal.Sign ℂ) :
    (twist ν ε).val.val.hom.app (simpleSum J form (τ := tau ν) none) =
      (beta ν ε : ℂ) • 𝟙 _ := by
  rw [twist, reducedBalanceEquiv_symm_simple, reduced_recovered, ← canonical_sign]
  congr 1
  rw [balanceWeight_red, Units.val_div_eq_div_val]
  change tau ν / (beta ν ε : ℂ) = (beta ν ε : ℂ)
  apply (div_eq_iff (beta ν ε).ne_zero).mpr
  rw [← sq, beta_sq]

/-- The self-inverse red object. This isomorphism fuses the actual strands
and its inverse splits the unique channel of the empty boundary. -/
def redSquareUnit (ν : Polarity) :
    simpleSum J form (τ := tau ν) none ⊗ simpleSum J form (τ := tau ν) none ≅ 𝟙_ (Category ν) := by
  let o := ThreeRedTrees.redChannels (I := J) (1 : Label)
  letI : Subsingleton (outputs J none none) := (ThreeRedTrees.redChannels (I := J)).symm.injective.subsingleton
  let e : simpleSum J form (τ := tau ν) none ⊗ simpleSum J form (τ := tau ν) none ≅
      simpleSum J form (τ := tau ν) (some 1) := {
    hom := simpleFusionP J form none none o
    inv := simpleFusionI J form none none o
    inv_hom_id := simpleFusion_cancel J form none none o
    hom_inv_id := by
      simpa only [Fintype.sum_subsingleton _ o] using simpleFusion_complete J form (τ := tau ν) none none }
  exact e ≪≫ eqToIso (TYChannels.DiagramModel.unit_strand form (τ := tau ν))

end
end TYSemigroups.Examples.SingletonComplexTwists
