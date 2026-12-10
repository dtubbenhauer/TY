import TYSemigroups.BlackStrandCrossing
import TYSemigroups.RedDiagramGeneration

/-! Right absorption acts on the entire two-red endomorphism algebra.
The action distinguishes exactly the fibres of the ideal retraction. -/
namespace TYSemigroups.Diagram.BlackStrand
open RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
/-- Fourier transform of channel translation, including the inverse
character for right absorption. Neither normalization nor braiding is needed. -/
theorem transport_u (s : S) (x : A) :
    transport I χ τ s (u D χ 0 0 x) = (χ.value x (I.retraction s))⁻¹ • u D χ 0 0 x := by
  classical
  let z := I.retraction s
  have hz : χ.value x z ≠ 0 := Units.ne_zero _
  have hc : χ.value x z • transport I χ τ s (u D χ 0 0 x) = u D χ 0 0 x := by
    simp only [u, e, place_zero, map_sum, map_smul, transport_binary, Finset.smul_sum, smul_smul]
    simpa only [χ.value_mul_right, mul_comm (χ.value x z)] using
      (Group.mulRight_bijective z).sum_comp (fun a : A => χ.value x a • binary D a)
  calc
    _ = (χ.value x z)⁻¹ • (χ.value x z • transport I χ τ s (u D χ 0 0 x)) := by
      rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
    _ = _ := congrArg (fun f : B D 0 => (χ.value x z)⁻¹ • f) hc

include H

/-- A two-red channel survives: cutting its projector back to the chosen
singleton gives the identity on that strand. -/
theorem binary_ne_zero (a : A) : binary D a ≠ 0 := by
  let t := ThreeRedTrees.redChannels (I := I) a
  let p := ofRaw D (Raw.proj none none t)
  let i := ofRaw D (Raw.incl none none t)
  have cancel : compQ D i p = ofRaw D (Raw.id (.one t.val)) := vertex_cancel D _ _ t
  have cut : compQ D (compQ D i (binary D a)) p = ofRaw D (Raw.id (.one t.val)) := by
    change compQ D (compQ D i (compQ D p i)) p = _
    rw [← compQ_assoc D i p i, cancel, compQ_id_left, cancel]
  intro hz
  apply strand_identity_ne_zero I χ τ H t.val
  rw [← cut, hz]
  simp

theorem binary_injective : Function.Injective (binary D) := by
  classical
  intro a b he
  by_contra hab
  have h := binary_mul D a b
  rw [if_neg hab, ← he, binary_mul, if_pos rfl] at h
  exact binary_ne_zero I χ H a h

theorem binary_clock_ne_zero (x : A) : u D χ 0 0 x ≠ 0 := by
  have hone : (1 : B D 0) ≠ 0 := by
    intro h
    apply binary_ne_zero I χ H 1
    calc binary D 1 = 1 * binary D 1 := (one_mul _).symm
         _ = 0 := by rw [h, zero_mul]
  intro hu
  apply hone
  have hm := u_mul D χ 0 0 x x⁻¹
  simpa only [hu, zero_mul, mul_inv_cancel, u_one] using hm.symm

variable [Fintype S]

/-- Agreement on binary projectors determines a map out of the whole
two-red algebra, by the generation part of Theorem 6C.1. -/
theorem binary_algHom_ext {C : Type*} [Semiring C] [Algebra k C]
    {F G : B D 0 →ₐ[k] C} (h : ∀ a : A, F (binary D a) = G (binary D a)) : F = G := by
  apply AlgHom.ext_of_adjoin_eq_top (diagram_generates I χ H 0)
  rintro _ ⟨⟨i,x⟩, rfl⟩
  simp only [u, e, place_zero, map_sum, map_smul, h]

/-- Transport represents the ambient multiplication on all coupons. -/
theorem transport_mul (s t : S) :
    transport I χ τ (s*t) = (transport I χ τ t).comp (transport I χ τ s) := by
  apply binary_algHom_ext I χ H
  intro a
  simp only [AlgHom.comp_apply, transport_binary, map_mul, mul_assoc]

/-- Two spectator labels give the same algebra operator precisely when they
have the same image in the group ideal. -/
theorem transport_eq_iff (s t : S) :
    transport I χ τ s = transport I χ τ t ↔ I.retraction s = I.retraction t := by
  constructor
  · intro he
    have atOne := DFunLike.congr_fun he (binary D 1)
    apply binary_injective I χ H
    simpa only [transport_binary, one_mul] using atOne
  · intro he
    apply binary_algHom_ext I χ H
    intro a
    rw [transport_binary, transport_binary, he]

/-- A spectator acts trivially on every coupon if and only if it retracts
to the identity of the ideal. No global identity is needed. -/
theorem transport_eq_id_iff (s : S) :
    transport I χ τ s = AlgHom.id k (B D 0) ↔ I.retraction s = 1 := by
  constructor
  · intro he
    apply binary_injective I χ H
    simpa only [transport_binary, one_mul, AlgHom.id_apply] using DFunLike.congr_fun he (binary D 1)
  · intro hs
    apply binary_algHom_ext I χ H
    intro a
    rw [transport_binary, hs, mul_one, AlgHom.id_apply]

/-- Each positive-word spectator operation is invertible on the entire
two-red algebra. An ideal-labelled strand with the inverse retraction
implements the inverse. -/
noncomputable def transportEquiv (s : S) : B D 0 ≃ₐ[k] B D 0 :=
  AlgEquiv.ofAlgHom (transport I χ τ s) (transport I χ τ (I.incl (I.retraction s)⁻¹))
    (by
      rw [← transport_mul I χ H, transport_eq_id_iff I χ H, map_mul, I.retraction_incl, inv_mul_cancel])
    (by
      rw [← transport_mul I χ H, transport_eq_id_iff I χ H, map_mul, I.retraction_incl, mul_inv_cancel])

@[simp] theorem transportEquiv_apply (s : S) (f : B D 0) :
    transportEquiv I χ H s f = transport I χ τ s f := rfl

@[simp] theorem transportEquiv_symm_apply (s : S) (f : B D 0) :
    (transportEquiv I χ H s).symm f = transport I χ τ (I.incl (I.retraction s)⁻¹) f := rfl

/-- Absorption of the ideal strands gives a faithful group action by
algebra automorphisms. -/
noncomputable def idealAction : A →* (B D 0 ≃ₐ[k] B D 0) where
  toFun a := transportEquiv I χ H (I.incl a)
  map_one' := by
    apply AlgEquiv.ext
    intro f
    change transport I χ τ (I.incl 1) f = f
    rw [(transport_eq_id_iff I χ H _).mpr (I.retraction_incl 1)]
    rfl
  map_mul' a b := by
    apply AlgEquiv.ext
    intro f
    change transport I χ τ (I.incl (a*b)) f =
      transport I χ τ (I.incl a) (transport I χ τ (I.incl b) f)
    rw [mul_comm a b, I.incl.map_mul, transport_mul I χ H, AlgHom.comp_apply]

theorem idealAction_injective : Function.Injective (idealAction I χ H) := by
  intro a b he
  have h := congrArg (fun e : B D 0 ≃ₐ[k] B D 0 => e (binary D 1)) he
  change transport I χ τ (I.incl a) (binary D 1) =
    transport I χ τ (I.incl b) (binary D 1) at h
  apply binary_injective I χ H
  simpa only [transport_binary, one_mul, I.retraction_incl] using h

/-- Every ambient spectator acts via the retraction into the faithful
local action, on every two-red endomorphism. -/
theorem transport_eq_idealAction (s : S) (f : B D 0) :
    transport I χ τ s f = idealAction I χ H (I.retraction s) f := by
  change _ = transport I χ τ (I.incl (I.retraction s)) f
  exact DFunLike.congr_fun ((transport_eq_iff I χ H _ _).mpr (I.retraction_incl _).symm) f

end TYSemigroups.Diagram.BlackStrand
