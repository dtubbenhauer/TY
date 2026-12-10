import TYSemigroups.LocalFourier
import Mathlib.Data.ZMod.Aut

/-! # The square action on cyclic TY bicharacters (Example 4E.13)

The element of the cyclic group corresponding to residue 1 is its
generator. Its identity corresponds to residue 0.
-/
namespace TYSemigroups.TYBicharacter.Cyclic
noncomputable section
open Multiplicative
variable {n : ℕ} [NeZero n] {k : Type*} [Field k]
local notation "G" => Multiplicative (ZMod n)

def generator (n : ℕ) : Multiplicative (ZMod n) := ofAdd 1

theorem generator_pow_val (x : G) : generator n ^ x.toAdd.val = x := by
  apply Multiplicative.toAdd.injective
  simp [generator, nsmul_eq_mul]

omit [NeZero n] in
theorem generator_entry (χ : TYBicharacter G k) (a b : ℕ) :
    χ.value (generator n^a) (generator n^b) = χ.value (generator n) (generator n) ^ (a*b) := by
  simp only [value, map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rw [← pow_mul, Nat.mul_comm]

/-- The permutation of strands induced by multiplying residues by a unit. -/
def relabelUnit (u : (ZMod n)ˣ) : G ≃* G where
  toEquiv := (AddAut.mulLeft u).toEquiv
  map_mul' := (AddAut.mulLeft u).map_add

theorem relabelUnit_generator (u : (ZMod n)ˣ) :
    relabelUnit u (generator n) = generator n ^ (u : ZMod n).val := by
  change ofAdd ((u : ZMod n)*1) = _
  rw [mul_one]
  exact (generator_pow_val (ofAdd (u : ZMod n))).symm

/-- The units act on the bicharacter parameter by their squares. -/
theorem isometry_iff (χ χ' : TYBicharacter G k) :
    (∃ f : G ≃* G, ∀ a b, χ'.value (f a) (f b) = χ.value a b) ↔
    ∃ u : (ZMod n)ˣ, χ'.value (generator n) (generator n) ^ ((u : ZMod n).val^2) =
      χ.value (generator n) (generator n) := by
  constructor
  · rintro ⟨f,hf⟩
    let e : ZMod n ≃+ ZMod n := { toEquiv := f.toEquiv, map_add' := f.map_mul }
    let u := ZMod.AddAutEquivUnits n e
    have hg : f (generator n) = generator n ^ (u : ZMod n).val :=
      (generator_pow_val (f (generator n))).symm
    exact ⟨u, by simpa only [hg, generator_entry, sq] using hf (generator n) (generator n)⟩
  · rintro ⟨u,hu⟩
    let f := relabelUnit u
    have hgg : χ'.value (f (generator n)) (f (generator n)) = χ.value (generator n) (generator n) := by
      simpa only [f, relabelUnit_generator, generator_entry, sq] using hu
    refine ⟨f, fun a b => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = generator n^i := ⟨_,(generator_pow_val a).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, b = generator n^j := ⟨_,(generator_pow_val b).symm⟩
    simp only [map_pow, value, map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val] at hgg ⊢
    rw [hgg]

end
end TYSemigroups.TYBicharacter.Cyclic
