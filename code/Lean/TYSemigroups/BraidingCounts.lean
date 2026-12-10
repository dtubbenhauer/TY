import TYSemigroups.BraidingClassification
import TYSemigroups.BraidingRefinements
import TYSemigroups.PivotalSigns
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Counting solutions and actual diagram braidings, including the one-channel case. -/
namespace TYSemigroups.TYBicharacter
variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)
variable [Fintype A] {τ : k} (H : (Fintype.card A : k) * τ^2=1)

include H in
private theorem beta_exists [IsAlgClosed k] (q : χ.Refinement) :
    ∃ β : kˣ, (β : k)^2=τ*q.gauss := by
  have ht : τ ≠ 0 := by rintro rfl; simp at H
  let c := Units.mk0 (τ*q.gauss) (mul_ne_zero ht (q.gauss_ne_zero H))
  obtain ⟨z, h⟩ := unit_square_root c
  exact ⟨z, by simpa [c] using congrArg Units.val h⟩

/-- For a fixed refinement the possible normalizations form a copy of the
square roots of one. This remains valid in characteristic two. -/
noncomputable def parametersSignEquiv [IsAlgClosed k] (H : (Fintype.card A : k) * τ^2=1) :
    χ.BraidingParameters τ ≃ χ.Refinement × Pivotal.Sign k := by
  choose B hB using beta_exists χ H
  have eq (p : χ.BraidingParameters τ) : p.β^2 = (B p.toRefinement)^2 := by
    apply Units.ext
    simp [p.beta_sq,hB]
  refine {
    toFun p := ⟨p.toRefinement,⟨p.β / B p.toRefinement,by simp [div_pow,eq]⟩⟩
    invFun r :=
      { toRefinement := r.1, β := r.2.1*B r.1, beta_sq := by
          rw [Units.val_mul, mul_pow, Pivotal.val_sq, one_mul, hB] }
    left_inv p := ?_
    right_inv r := ?_ }
  · apply BraidingParameters.ext
    · rfl
    · exact div_mul_cancel _ _
  · obtain ⟨q,s⟩ := r
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    exact mul_div_cancel_right _ _

include H in
theorem parameters_nonempty [IsAlgClosed k] (ha : ∀ a : A, a*a=1) :
    Nonempty (χ.BraidingParameters τ) := by
  obtain ⟨q⟩ := refinement_nonempty χ ha
  obtain ⟨β,hβ⟩ := beta_exists χ H q
  exact ⟨⟨q,β,hβ⟩⟩

include H in
theorem card_parameters [IsAlgClosed k] (ha : ∀ a : A, a*a=1) :
    Nat.card (χ.BraidingParameters τ) = Fintype.card A * (if ringChar k=2 then 1 else 2) := by
  obtain ⟨d,hd⟩ := Group.exponent_dvd_card (G := A)
  letI : NeZero ((Monoid.exponent A : ℕ) : k) := ⟨by
    intro hz
    rw [hd,Nat.cast_mul,hz,zero_mul,zero_mul] at H
    exact zero_ne_one H⟩
  obtain ⟨q⟩ := refinement_nonempty χ ha
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A k
  rw [Nat.card_congr (parametersSignEquiv χ H),Nat.card_prod, Pivotal.card_sign,
    ← Nat.card_congr (characterEquiv χ q), Nat.card_congr dual.toEquiv, Nat.card_eq_fintype_card]

omit [Fintype A] in
include χ in
/-- In characteristic two all square-one values of the pairing are one.
Nondegeneracy then collapses the elementary abelian group to its identity. -/
theorem trivial_of_char_two (ha : ∀ a : A, a*a=1) (hc : ringChar k=2) (a : A) : a=1 := by
  by_contra hn
  obtain ⟨b,hb⟩ := χ.nondegenerate a hn
  have inv := pairing_self_inverse (χ := χ) ha a b
  have h : (χ.pairing a b : k) * (χ.pairing a b : k) = 1 := by
    exact congrArg Units.val ((congrArg (fun z => z * χ.pairing a b) inv).symm.trans (inv_mul_cancel _))
  rcases mul_self_eq_one_iff.mp h with e | e
  · exact hb (Units.ext e)
  · exact hb (Units.ext (e.trans (neg_one_eq_one_iff.mpr hc)))

end TYSemigroups.TYBicharacter
namespace TYSemigroups.Diagram.Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k] [IsAlgClosed k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "D" => additiveSemigroupal (globalRelations I χ τ)
include H

theorem algebraicallyClosed_existence :
    Nonempty (D).Braiding ↔ (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) := by
  rw [diagramBraiding_nonempty_iff I χ H]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun ⟨hc,ha⟩ => ⟨hc,ha,χ.parameters_nonempty H ha⟩⟩

theorem card_diagramBraidings (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    Nat.card (D).Braiding = Fintype.card A * (if ringChar k=2 then 1 else 2) :=
  (Nat.card_congr (diagramBraidingEquiv I χ H hc ha)).trans (χ.card_parameters H ha)

theorem card_diagramBraidings_nontrivial (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1)
    (hn : 1 < Fintype.card A) : Nat.card (D).Braiding = 2*Fintype.card A := by
  have nch : ringChar k ≠ 2 := by
    intro h
    haveI : Subsingleton A := ⟨fun a b =>
      (χ.trivial_of_char_two ha h a).trans (χ.trivial_of_char_two ha h b).symm⟩
    letI : Unique A := uniqueOfSubsingleton 1
    simp [Fintype.card_unique] at hn
  rw [card_diagramBraidings I χ H hc ha, if_neg nch, Nat.mul_comm]

theorem card_diagramBraidings_one [Subsingleton A] (hc : ∀ s t : S, s*t=t*s) :
    Nat.card (D).Braiding = if ringChar k=2 then 1 else 2 := by
  letI : Unique A := uniqueOfSubsingleton 1
  rw [card_diagramBraidings I χ H hc (fun _ => Subsingleton.elim _ _),Fintype.card_unique,one_mul]

end TYSemigroups.Diagram.Braiding
