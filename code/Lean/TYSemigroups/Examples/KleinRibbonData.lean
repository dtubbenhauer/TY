import TYSemigroups.Examples.BlackStrandAccess
import TYSemigroups.Examples.BraidingOutsideIdeal
import TYSemigroups.BalanceClassification
import TYSemigroups.RedCrossingSquare
import Mathlib.Data.Matrix.Notation

/-! The three complex rank-two choices in Examples 8G.2 and 8G.3.
The label order is the unit, the two coordinate generators, and their product. -/
open CategoryTheory
namespace TYSemigroups.Examples.KleinRibbon
open ComplexOrderTwo Diagram Diagram.Braiding
noncomputable section

abbrev A := C₂ × C₂
abbrev J := GroupIdeal.whole A
abbrev τ := (1/2 : ℂ)

def x : A := (g,1)
def y : A := (1,g)
def xy : A := (g,g)

def labels : Fin 4 → A := ![1,x,y,xy]

theorem sum_four {M : Type*} [AddCommMonoid M] (f : A → M) :
    ∑ a, f a = f 1 + f x + f y + f xy := by
  have h : (Finset.univ : Finset A) = {1,x,y,xy} := by decide
  rw [h, Finset.sum_insert (by decide : (1:A) ∉ ({x,y,xy} : Finset A)),
    Finset.sum_insert (by decide : x ∉ ({y,xy} : Finset A)),
    Finset.sum_insert (by decide : y ∉ ({xy} : Finset A)), Finset.sum_singleton]
  ac_rfl

/-- The symplectic form pairs opposite coordinates. -/
def symplectic : TYBicharacter A ℂ where
  pairing := BlackStrandAccess.dot.pairing.comp (MulEquiv.prodComm : A ≃* A).toMonoidHom
  symmetric a b := by
    change bicharacter.pairing a.2 b.1 * bicharacter.pairing a.1 b.2 =
      bicharacter.pairing b.2 a.1 * bicharacter.pairing b.1 a.2
    rw [bicharacter.symmetric a.2 b.1, bicharacter.symmetric a.1 b.2, mul_comm]
  nondegenerate a ha := by
    apply BlackStrandAccess.dot.nondegenerate a.swap
    intro h
    apply ha
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

inductive Choice | alternating | signedAlternating | diagonal

def form : Choice → TYBicharacter A ℂ
  | .alternating | .signedAlternating => symplectic
  | .diagonal => BlackStrandAccess.dot

private def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The two middle labels have equal weights in all three of the examples. -/
def weights (d : Choice) (a : A) : ℂˣ :=
  if a = 1 then 1 else if a = xy then -1 else
    match d with
    | .alternating => 1
    | .signedAlternating => -1
    | .diagonal => iUnit

theorem bichar_right_one (a : C₂) : bicharacter.value a 1 = 1 := by
  rw [bicharacter.value_symm, bicharacter.value_one_left]

theorem value_formula (d : Choice) (a b : A) :
    (form d).value a b =
      match d with
      | .alternating | .signedAlternating =>
        bicharacter.value a.2 b.1 * bicharacter.value a.1 b.2
      | .diagonal => bicharacter.value a.1 b.1 * bicharacter.value a.2 b.2 := by
  cases d <;> rfl

theorem label_cases (a : A) : a=1 ∨ a=x ∨ a=y ∨ a=xy :=
  (by decide : ∀ a : A, a=1 ∨ a=x ∨ a=y ∨ a=xy) a


set_option maxHeartbeats 1500000 in
private theorem weight_twist (d : Choice) (a b : A) :
    weights d (a*b) = weights d a * weights d b * (form d).pairing a b := by
  apply Units.ext
  change (weights d (a*b) : ℂ) =
    (weights d a : ℂ) * (weights d b : ℂ) * (form d).value a b
  rw [value_formula]
  rcases label_cases a with rfl|rfl|rfl|rfl <;>
    rcases label_cases b with rfl|rfl|rfl|rfl <;> cases d <;>
    norm_num [weights, xy, x, y, iUnit, g_ne_one, Ne.symm g_ne_one, Prod.mul_def, Prod.ext_iff, bichar_right_one]

def refinement (d : Choice) : (form d).Refinement := ⟨weights d,weight_twist d⟩

theorem gauss_table (d : Choice) : (refinement d).gauss =
    match d with | .alternating => 2 | .signedAlternating => -2 | .diagonal => 2 * Complex.I := by
  rw [TYBicharacter.Refinement.gauss, sum_four]
  cases d <;> norm_num [refinement, weights, x, y, xy, iUnit, Prod.ext_iff, g_ne_one, Ne.symm g_ne_one]
  ring

def phase : ℂ := Complex.exp ((Real.pi : ℂ)/4*Complex.I)

theorem phase_sq : phase^2 = Complex.I := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

def beta : Choice → ℂˣ
  | .alternating => 1
  | .signedAlternating => iUnit
  | .diagonal => Units.mk0 phase (Complex.exp_ne_zero _)

def parameters (d : Choice) : (form d).BraidingParameters τ where
  toRefinement := refinement d
  β := beta d
  beta_sq := by
    rw [gauss_table]
    cases d <;> simp [beta, iUnit, phase_sq]

theorem normalized : (Fintype.card A : ℂ) * τ^2 = 1 := BlackStrandAccess.normalization

theorem expTwo : ∀ a : A, a*a = 1 := by decide

abbrev diagrams (d : Choice) := globalRelations J (form d) τ

def braiding (d : Choice) : (additiveSemigroupal (diagrams d)).Braiding :=
  (diagramBraidingEquiv J (form d) normalized mul_comm expTwo).symm (parameters d)

theorem extracted (d : Choice) : parametersOfDiagram J (form d) normalized (braiding d) = parameters d :=
  (diagramBraidingEquiv J (form d) normalized mul_comm expTwo).apply_symm_apply _

def twist (d : Choice) : Semigroupal.Balance (braiding d) :=
  (diagramBalanceEquiv J (form d) normalized (braiding d)).symm (Pivotal.plusSign ℂ)

theorem red_twist (d : Choice) : (twist d).val.hom.app (balanceStrand J (form d) (τ := τ) none) =
    ((beta d : ℂ)⁻¹) • 𝟙 _ := by
  rw [balance_red J (form d) normalized, extracted, twist, Equiv.apply_symm_apply]
  simp [parameters, Pivotal.plusSign]

/-- The sign used here is exactly the §7D positive-dimensional pivot. -/
theorem canonical_sign : Pivotal.plusSign ℂ = Pivotal.positiveSign normalized := by
  apply (Pivotal.redDimension_positive_iff normalized _).mp
  norm_num [Pivotal.redDimension,Pivotal.plusSign]

/-- Explicit canonical red twists in the three rows of §8G. -/
theorem red_twist_table (d : Choice) :
    (twist d).val.hom.app (balanceStrand J (form d) (τ := τ) none) =
    (match d with | .alternating => 1 | .signedAlternating => -Complex.I
                  | .diagonal => Complex.exp (-((Real.pi : ℂ)/4*Complex.I))) • 𝟙 _ := by
  rw [red_twist]
  cases d <;> simp [beta,iUnit,phase,Complex.exp_neg,Complex.inv_I]

/-- Resolve the positive crossing of the actual additive braiding into tree projectors. -/
theorem crossing (d : Choice) : redCrossing J (form d) (braiding d) =
    ∑ a : A, ((beta d : ℂ) / (weights d a : ℂ)) • RedSites.binary (diagrams d) a := by
  rw [redCrossing_eq_sum J (form d) normalized, extracted]
  rfl

/-- Named generators have black twists -1 for the dot form and +1 for the alternating forms. -/
theorem black_twist (d : Choice) (a : A) :
    (twist d).val.hom.app (balanceStrand J (form d) (τ := τ) (some a)) =
      (match d with
       | .alternating | .signedAlternating => 1
       | .diagonal => if a=x ∨ a=y then -1 else 1 : ℂ) • 𝟙 _ := by
  rw [balance_black J (form d) normalized]
  congr 1
  change (form d).value (J.retraction (J.incl a)) (J.retraction (J.incl a)) = _
  rw [J.retraction_incl, value_formula]
  rcases label_cases a with rfl|rfl|rfl|rfl <;> cases d <;>
    norm_num [x,y,xy,g_ne_one, Ne.symm g_ne_one, Prod.ext_iff,bichar_right_one]

/-- Reindexing the §4E Fourier matrix in the paper's label order. -/
theorem fourier_table (d : Choice) (ν : ℂ) (i j : Fin 4) :
    (form d).fourier (ν/2) (labels i) (labels j) = (ν/2) *
      (match d with
      | .alternating | .signedAlternating =>
        !![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; 1,-1,-1,1]
      | .diagonal => !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1] :
      Matrix (Fin 4) (Fin 4) ℂ) i j := by
  rw [TYBicharacter.fourier_apply, value_formula]
  congr 1
  cases d <;> fin_cases i <;> fin_cases j <;>
    norm_num [labels, x,y,xy,bichar_right_one, Matrix.of_apply, Matrix.cons_val]

theorem crossing_alternating : redCrossing J (form .alternating) (braiding .alternating) =
    RedSites.binary (diagrams .alternating) 1 + RedSites.binary _ x +
    RedSites.binary _ y - RedSites.binary _ xy := by
  rw [crossing, sum_four]
  simp [weights,beta,x,y,xy,Prod.ext_iff,g_ne_one, Ne.symm g_ne_one, sub_eq_add_neg]

theorem crossing_signed : redCrossing J (form .signedAlternating) (braiding .signedAlternating) =
    Complex.I • (RedSites.binary (diagrams .signedAlternating) 1 - RedSites.binary _ x -
    RedSites.binary _ y - RedSites.binary _ xy) := by
  rw [crossing, sum_four]
  simp [weights,beta,iUnit,x,y,xy,Prod.ext_iff,g_ne_one, Ne.symm g_ne_one, smul_sub, div_eq_mul_inv, sub_eq_add_neg]

theorem crossing_diagonal : redCrossing J (form .diagonal) (braiding .diagonal) =
    phase • (RedSites.binary (diagrams .diagonal) 1 + (-Complex.I) • RedSites.binary _ x +
    (-Complex.I) • RedSites.binary _ y - RedSites.binary _ xy) := by
  rw [crossing, sum_four]
  simp [weights,beta,iUnit,x,y,xy,Prod.ext_iff,g_ne_one, Ne.symm g_ne_one, smul_sub, smul_add, smul_smul,
    div_eq_mul_inv, Complex.inv_I, sub_eq_add_neg]

theorem symplectic_self (a : A) : symplectic.value a a = 1 := by
  change (form .alternating).value a a = _
  rw [value_formula]
  rcases label_cases a with rfl|rfl|rfl|rfl <;> norm_num [x,y,xy,bichar_right_one]

theorem square_alternating :
    (redCrossing J (form .alternating) (braiding .alternating))^2 = 1 := by
  rw [redCrossing_sq J _ normalized, extracted]
  change (1 : ℂ)^2 • (∑ a : A, symplectic.value a a • RedSites.binary _ a) = _
  simp only [symplectic_self, one_pow, one_smul]
  exact ThreeRedTrees.binary_complete _

theorem square_signed :
    (redCrossing J (form .signedAlternating) (braiding .signedAlternating))^2 = -1 := by
  rw [redCrossing_sq J _ normalized, extracted]
  change Complex.I^2 • (∑ a : A, symplectic.value a a • RedSites.binary _ a) = _
  simp only [symplectic_self, one_smul, Complex.I_sq, neg_one_smul]
  exact congrArg Neg.neg (ThreeRedTrees.binary_complete _)

/-- The untwisted symplectic refinement is symmetric on all diagram sums. -/
theorem alternating_symmetric (X Y : DiagramSum (diagrams .alternating)) :
    ((braiding .alternating).app X Y).hom ≫ ((braiding .alternating).app Y X).hom = 𝟙 _ := by
  let E := additiveEvaluation J (form .alternating) τ normalized
  have trivial (Z : DiagramSum (diagrams .alternating)) :
      (twist .alternating).val.hom.app Z = 𝟙 Z := by
    apply E.map_injective
    refine Eq.trans ?_ (E.map_id Z).symm
    change (additiveEvaluation J (form .alternating) τ normalized).map
      (((diagramBalanceEquiv J _ normalized _).symm (Pivotal.plusSign ℂ)).val.hom.app Z) = _
    rw [diagramBalanceEquiv_symm_app, extracted]
    funext t
    change (balanceWeight J (form .alternating) (parameters .alternating)
      (Pivotal.plusSign ℂ) t : ℂ) • LinearMap.id = _
    have w : (balanceWeight J (form .alternating) (parameters .alternating)
          (Pivotal.plusSign ℂ) t : ℂ) = 1 := by
      cases t with
      | none => simp [parameters,beta,Pivotal.plusSign]
      | some a => exact symplectic_self _
    rw [w, one_smul]
    rfl
  have h := (twist .alternating).property X Y
  rw [trivial, trivial, trivial, (additiveSemigroupal (diagrams .alternating)).tensor_id X Y] at h
  exact (Category.id_comp _).symm.trans h.symm

end
end TYSemigroups.Examples.KleinRibbon
