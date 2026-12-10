import TYSemigroups.TYCyclicParameters
import TYSemigroups.TYDataExistence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Coordinates of complex cyclic TY bicharacters

Relative to any one nondegenerate pairing, another is obtained uniquely
by multiplying the first argument by a unit modulo the group order.
-/
namespace TYSemigroups.TYBicharacter.Cyclic
noncomputable section
open Multiplicative
variable {n : ℕ} [NeZero n]
local notation "G" => Multiplicative (ZMod n)

theorem relabelUnit_pow (u : (ZMod n)ˣ) (a : G) :
    relabelUnit u a = a ^ (u : ZMod n).val := by
  apply toAdd.injective
  change (u : ZMod n) * a.toAdd = _
  simp [nsmul_eq_mul]

def rescale (χ : TYBicharacter G ℂ) (u : (ZMod n)ˣ) : TYBicharacter G ℂ where
  pairing := χ.pairing.comp (relabelUnit u).toMonoidHom
  symmetric a b := by
    change χ.pairing (relabelUnit u a) b = χ.pairing (relabelUnit u b) a
    simp only [relabelUnit_pow, map_pow, MonoidHom.pow_apply, χ.symmetric a b]
  nondegenerate a ha := χ.nondegenerate _ (fun he => ha ((relabelUnit u).map_eq_one_iff.mp he))

omit [NeZero n] in
private theorem pairing_inj (χ : TYBicharacter G ℂ) : Function.Injective χ.pairing := by
  intro a b h
  by_contra ne
  obtain ⟨c,hc⟩ := χ.nondegenerate (a/b) (div_ne_one.mpr ne)
  apply hc
  simp [map_div, h]

private def perfect (χ : TYBicharacter G ℂ) : G ≃* (G →* ℂˣ) := by
  letI : NeZero ((Nat.card G : ℕ) : ℂ) := ⟨by exact_mod_cast (show 0 < Nat.card G from Nat.card_pos).ne'⟩
  let e := (IsCyclic.monoidHom_equiv_self G ℂ).some
  refine MulEquiv.ofBijective χ.pairing ⟨pairing_inj χ, ?_⟩
  have hs := Finite.surjective_of_injective (f := fun a : G => e (χ.pairing a))
    (e.injective.comp (pairing_inj χ))
  intro z
  obtain ⟨a,ha⟩ := hs (e z)
  exact ⟨a,e.injective ha⟩

def residue (f : G ≃* G) : (ZMod n)ˣ :=
  ZMod.AddAutEquivUnits n ({ toEquiv := f.toEquiv, map_add' := f.map_mul } : ZMod n ≃+ ZMod n)

omit [NeZero n] in
theorem relabel_residue (f : G ≃* G) : relabelUnit (residue f) = f := by
  let a : ZMod n ≃+ ZMod n := { toEquiv := f.toEquiv, map_add' := f.map_mul }
  have e := (ZMod.AddAutEquivUnits n).symm_apply_apply a
  ext x
  exact DFunLike.congr_fun e x

@[simp] theorem rescale_generator (χ : TYBicharacter G ℂ) (u : (ZMod n)ˣ) :
    (rescale χ u).value (generator n) (generator n) =
      χ.value (generator n) (generator n) ^ (u : ZMod n).val := by
  change χ.value (relabelUnit u (generator n)) (generator n) = _
  simp [relabelUnit_pow, value]

def bicharacterEquivUnits (χ : TYBicharacter G ℂ) : (ZMod n)ˣ ≃ TYBicharacter G ℂ := by
  apply Equiv.ofBijective (rescale χ)
  constructor
  · intro u v h
    apply Units.ext
    have he : χ.pairing (relabelUnit u (generator n)) = χ.pairing (relabelUnit v (generator n)) :=
      congrArg (fun w : TYBicharacter G ℂ => w.pairing (generator n)) h
    have eq := congrArg toAdd (pairing_inj χ he)
    change (u:ZMod n)*1 = (v:ZMod n)*1 at eq
    simpa using eq
  · intro ψ
    let f := (perfect ψ).trans (perfect χ).symm
    refine ⟨residue f,?_⟩
    have h : (rescale χ (residue f)).pairing = ψ.pairing := by
      apply MonoidHom.ext
      intro a
      change χ.pairing (relabelUnit (residue f) a) = _
      rw [relabel_residue]
      exact (perfect χ).apply_symm_apply ((perfect ψ) a)
    cases hr : rescale χ (residue f)
    rw [hr] at h
    cases ψ
    cases h
    rfl

end
end TYSemigroups.TYBicharacter.Cyclic
