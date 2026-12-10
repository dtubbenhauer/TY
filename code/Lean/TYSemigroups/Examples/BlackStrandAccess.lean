import TYSemigroups.ComplexOrderTwoData
import TYSemigroups.FirstSiteCriterion
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Two six-element commutative monoids with the same Klein four group ideal. -/
namespace TYSemigroups.Examples.BlackStrandAccess
open ComplexOrderTwo
abbrev A := C₂ × C₂

/-- The characteristic label for the dot pairing. -/
def diag : A := (g,g)
/-- The retraction of the nonidentity outside label. -/
def shift : Bool → A
  | false => diag
  | true => (1,g)

/-- The four ideal labels and two outside labels, with the multiplication chosen by b. -/
def Ambient (_b : Bool) := A ⊕ Bool

instance (b : Bool) : Fintype (Ambient b) := inferInstanceAs (Fintype (A ⊕ Bool))
instance (b : Bool) : DecidableEq (Ambient b) := inferInstanceAs (DecidableEq (A ⊕ Bool))

def inside {b : Bool} (a : A) : Ambient b := Sum.inl a
def extra (b : Bool) : Ambient b := Sum.inr true

private def prod (b : Bool) : Ambient b → Ambient b → Ambient b
  | .inr false, t => t
  | t, .inr false => t
  | .inl a, .inl c => .inl (a*c)
  | .inr true, .inl a | .inl a, .inr true => .inl (a * shift b)
  | .inr true, .inr true => if b then .inr false else .inl 1

instance (b : Bool) : CommMonoid (Ambient b) where
  mul := prod b
  one := Sum.inr false
  mul_assoc := by cases b <;> decide
  one_mul := by cases b <;> decide
  mul_one := by cases b <;> decide
  mul_comm := by cases b <;> decide

theorem card_ambient (b : Bool) : Fintype.card (Ambient b) = 6 := by cases b <;> decide

def ideal (b : Bool) : GroupIdeal A (Ambient b) where
  incl := {toFun := inside, map_mul' := by intros; rfl}
  incl_injective := fun _ _ h => Sum.inl.inj h
  left_closed := by
    intro s a
    change A ⊕ Bool at s
    rcases s with c | t
    · exact ⟨c*a,rfl⟩
    · cases t
      · exact ⟨a,rfl⟩
      · exact ⟨a*shift b,rfl⟩
  right_closed := by
    intro a s
    change A ⊕ Bool at s
    rcases s with c | t
    · exact ⟨a*c,rfl⟩
    · cases t
      · exact ⟨a,rfl⟩
      · exact ⟨a*shift b,rfl⟩

def outside (b : Bool) : Set (Ambient b) := (Set.range (ideal b).incl)ᶜ

theorem extra_outside (b : Bool) : extra b ∈ outside b := by
  rintro ⟨a,h⟩
  cases h

theorem outside_cases {b : Bool} {s : Ambient b} (h : s ∈ outside b) :
    s = 1 ∨ s = extra b := by
  change A ⊕ Bool at s
  rcases s with a | t
  · exact (h ⟨a,rfl⟩).elim
  · cases t
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem retract_extra (b : Bool) : (ideal b).retraction (extra b) = shift b := by
  apply (ideal b).incl_injective
  rw [(ideal b).incl_retraction]
  change inside ((1 : A)*shift b) = _
  rw [one_mul]
  rfl

theorem extra_square_local : extra false * extra false = (ideal false).localUnit := rfl
theorem extra_square_global : extra true * extra true = 1 := rfl

/-- The square of the extra outside label gives a global unit only in the second monoid. -/
theorem ambients_nonisomorphic : ¬ Nonempty (Ambient false ≃* Ambient true) := by
  rintro ⟨e⟩
  have only_one : ∀ x y : Ambient false, x*y=1 → x=1 := by decide
  have h : e.symm (extra true) * e.symm (extra true) = 1 := by
    rw [← map_mul, extra_square_global, map_one]
  have hx := only_one _ _ h
  have eq : extra true = 1 := by simpa using congrArg e hx
  exact (by decide : extra true ≠ 1) eq

/-- Product of the two standard complex order-two bicharacters. -/
def dot : TYBicharacter A ℂ where
  pairing :=
    { toFun a := (bicharacter.pairing a.1).comp (MonoidHom.fst C₂ C₂) *
                 (bicharacter.pairing a.2).comp (MonoidHom.snd C₂ C₂)
      map_one' := by ext b; simp
      map_mul' a c := by ext b; simp; ac_rfl }
  symmetric a b := by
    change bicharacter.pairing a.1 b.1 * bicharacter.pairing a.2 b.2 = _
    rw [bicharacter.symmetric a.1 b.1, bicharacter.symmetric a.2 b.2]
    rfl
  nondegenerate a ha := by
    by_cases h : a.1 = 1
    · have h₂ : a.2 ≠ 1 := fun e => ha (Prod.ext h e)
      obtain ⟨y,hy⟩ := bicharacter.nondegenerate a.2 h₂
      refine ⟨(1,y),?_⟩
      simpa using hy
    · obtain ⟨y,hy⟩ := bicharacter.nondegenerate a.1 h
      refine ⟨(y,1),?_⟩
      simpa using hy

theorem dot_diag (a : A) : dot.value diag a = dot.value a a := by
  obtain ⟨x,y⟩ := a
  change bicharacter.value g x * bicharacter.value g y =
    bicharacter.value x x * bicharacter.value y y
  have right_one (z : C₂) : bicharacter.value z 1 = 1 :=
    (bicharacter.value_symm _ _).trans (bicharacter.value_one_left _)
  rcases cases_eq x with rfl | rfl <;> rcases cases_eq y with rfl | rfl <;>
    simp [right_one]

theorem normalization : (Fintype.card A : ℂ) * (1/2 : ℂ)^2 = 1 := by
  rw [show Fintype.card A = 4 by decide]
  norm_num

private def diagonalSubgroup : Subgroup A where
  carrier := {a | a.1 = a.2}
  one_mem' := rfl
  mul_mem' := by intro a b h e; change a.1*b.1=a.2*b.2; rw [h,e]
  inv_mem' := by intro a h; change a.1⁻¹ = a.2⁻¹; rw [h]

theorem first_closure_ne_top :
    Subgroup.closure (insert diag ((ideal false).retraction '' outside false)) ≠ ⊤ := by
  intro e
  have h : Subgroup.closure (insert diag ((ideal false).retraction '' outside false)) ≤
      diagonalSubgroup := by
    apply (Subgroup.closure_le _).mpr
    rintro z (rfl | ⟨s,hs,rfl⟩)
    · rfl
    · rcases outside_cases hs with rfl | rfl
      · rw [(ideal false).retraction_one]
        exact diagonalSubgroup.one_mem
      · rw [retract_extra]
        rfl
  have w := h (show ((1,g) : A) ∈ _ from e.symm ▸ Subgroup.mem_top _)
  exact g_ne_one (show (1:C₂)=g from w).symm

theorem second_closure_eq_top :
    Subgroup.closure (insert diag ((ideal true).retraction '' outside true)) = ⊤ := by
  let K := Subgroup.closure (insert diag ((ideal true).retraction '' outside true))
  have h₁ : diag ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have h₂ : shift true ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _
    ⟨extra true,extra_outside _,retract_extra _⟩)
  apply top_unique
  rintro ⟨x,y⟩ _
  rcases cases_eq x with rfl | rfl <;> rcases cases_eq y with rfl | rfl
  · exact K.one_mem
  · exact h₂
  · exact K.mul_mem h₁ h₂
  · exact h₁

open Diagram Diagram.Braiding

private theorem squares_one : ∀ a : A, a*a=1 := by decide

private noncomputable def imaginary : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private noncomputable def bitRefinement : bicharacter.Refinement where
  q a := if a = 1 then 1 else imaginary
  twist a b := by
    rcases cases_eq a with rfl | rfl <;> rcases cases_eq b with rfl | rfl <;> simp [g_ne_one]
    apply Units.ext
    change (1 : ℂ) = Complex.I * Complex.I * bicharacter.value g g
    simp

/-- On the Klein four group this is q(a)=i^wt(a). -/
noncomputable def refinement : dot.Refinement where
  q a := bitRefinement.q a.1 * bitRefinement.q a.2
  twist a b := by
    change bitRefinement.q (a.1*b.1) * bitRefinement.q (a.2*b.2) = _
    rw [bitRefinement.twist, bitRefinement.twist]
    change _ = _ * _ * (bicharacter.pairing a.1 b.1 * bicharacter.pairing a.2 b.2)
    ac_rfl

private theorem gauss_eq : refinement.gauss = (1 + Complex.I)^2 := by
  classical
  have univ : (Finset.univ : Finset C₂) = {1,g} := by ext a; simp [cases_eq a]
  rw [TYBicharacter.Refinement.gauss, Fintype.sum_prod_type, add_sq, Complex.I_sq]
  simp [univ, g_ne_one, Ne.symm g_ne_one, refinement, bitRefinement, imaginary]
  ring

private noncomputable def betaValue : ℂ := (1 + Complex.I) / ComplexOrderTwo.sqrtTwo

theorem betaValue_sq : betaValue^2 = Complex.I := by
  rw [betaValue, div_pow, sqrtTwo_sq, add_sq, Complex.I_sq]
  ring

/-- The common complex parameters have τ=1/2, q(a)=i^wt(a) and β=(1+i)/√2. -/
noncomputable def parameters : dot.BraidingParameters (1/2 : ℂ) where
  toRefinement := refinement
  β := Units.mk0 betaValue (by intro h; have e := betaValue_sq; rw [h,zero_pow (by decide)] at e; exact Complex.I_ne_zero e.symm)
  beta_sq := by
    change betaValue^2 = _
    rw [betaValue_sq, gauss_eq, add_sq, Complex.I_sq]
    ring

/-- Coordinates of the explicit quadratic refinement. -/
theorem parameters_q (x y : C₂) : (parameters.q (x,y) : ℂ) =
    (if x = 1 then 1 else Complex.I) * (if y = 1 then 1 else Complex.I) := by
  rcases cases_eq x with rfl | rfl <;> rcases cases_eq y with rfl | rfl <;>
    simp [parameters, refinement, bitRefinement, imaginary, g_ne_one]

theorem parameters_q_swap (a : A) : parameters.q a.swap = parameters.q a :=
  mul_comm _ _

theorem parameters_beta : (parameters.β : ℂ) = (1 + Complex.I) / sqrtTwo := rfl

theorem dot_value (a b : A) :
    dot.value a b = bicharacter.value a.1 b.1 * bicharacter.value a.2 b.2 := rfl

noncomputable abbrev diagrams (b : Bool) := additiveSemigroupal (globalRelations (ideal b) dot (1/2 : ℂ))

/-- Use the same input parameters for each six-element ambient category. -/
noncomputable def braiding (b : Bool) (p : dot.BraidingParameters (1/2 : ℂ)) :
    (diagrams b).Braiding :=
  (diagramBraidingEquiv (ideal b) dot normalization mul_comm squares_one).symm p

theorem extracted_parameters (b : Bool) (p : dot.BraidingParameters (1/2 : ℂ)) :
    diagramBraidingEquiv (ideal b) dot normalization mul_comm squares_one (braiding b p) = p :=
  Equiv.apply_symm_apply _ _

open BlackStrand

private theorem extra_coefficient (b : Bool) :
    ((parametersOfDiagram (ideal b) dot normalization (braiding b parameters)).q
      ((ideal b).retraction (extra b)) : ℂ) = if b then Complex.I else -1 := by
  have extracted : parametersOfDiagram (ideal b) dot normalization (braiding b parameters) =
      parameters := extracted_parameters b parameters
  rw [extracted, retract_extra]
  cases b <;> simp [parameters, refinement, bitRefinement, imaginary, shift, diag, g_ne_one]

/-- The raw outside diagrams have scalar normalizations −1 and i in the two ambients. -/
theorem extra_spectator (b : Bool) :
    (if b then Complex.I else -1) • spectator (ideal b) dot (braiding b parameters) (extra b) =
      RedSites.u (globalRelations (ideal b) dot (1/2 : ℂ)) dot 0 0 (shift b) := by
  have h := spectator_eq_clock (ideal b) dot normalization (braiding b parameters) (extra b)
  rw [extra_coefficient, retract_extra] at h
  exact h

/-- The subalgebra generated by the positive red crossings and all first-site outside spectators. -/
noncomputable def accessible (b : Bool) (p : dot.BraidingParameters (1/2 : ℂ))
    (n : ℕ) (hn : 2 ≤ n) :=
  Algebra.adjoin ℂ (Set.range (positiveCrossingOnPower (ideal b) dot (braiding b p) n hn) ∪
    firstSpectatorOnPower (ideal b) dot normalization (braiding b p) n hn '' outside b)

/-- Two nonisomorphic six-element monoids with identical local parameters give different
red diagram algebras from their outside labels at every n ≥ 2. -/
theorem different_access_same_parameters (p : dot.BraidingParameters (1/2 : ℂ))
    (n : ℕ) (hn : 2 ≤ n) :
    accessible false p n hn ≠ ⊤ ∧ accessible true p n hn = ⊤ := by
  constructor
  · exact fun h => first_closure_ne_top
      ((power_positive_generation_iff (ideal false) dot normalization (braiding false p)
          n hn (outside false) diag dot_diag).mp h)
  · exact (power_positive_generation_iff (ideal true) dot normalization (braiding true p)
      n hn (outside true) diag dot_diag).mpr second_closure_eq_top

/-- Parameter-free specialization with q(a)=i^wt(a), τ=1/2, β=(1+i)/√2. -/
theorem six_element_separation (n : ℕ) (hn : 2 ≤ n) :
    accessible false parameters n hn ≠ ⊤ ∧ accessible true parameters n hn = ⊤ :=
  different_access_same_parameters parameters n hn

/-- Both ambient categories have the same sixteen-dimensional three-red diagram algebra. -/
theorem ambient_three_finrank (b : Bool) :
    Module.finrank ℂ (CategoryTheory.End (Object.mk (R := globalRelations (ideal b) dot (1/2 : ℂ))
      (Word.redPower 3 (by decide)))) = 16 := by
  rw [RedBlocks.finrank_end_redPower (ideal b) dot (1/2 : ℂ) normalization]
  decide

/-- The second monoid realizes all sixteen dimensions with its two outside labels. -/
theorem accessible_true_three_finrank :
    Module.finrank ℂ (accessible true parameters 3 (by decide)) = 16 := by
  rw [(six_element_separation 3 (by decide)).2]
  exact Subalgebra.topEquiv.toLinearEquiv.finrank_eq.trans (ambient_three_finrank true)

end TYSemigroups.Examples.BlackStrandAccess
