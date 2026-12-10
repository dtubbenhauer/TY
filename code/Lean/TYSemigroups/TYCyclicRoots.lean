import TYSemigroups.TYCyclicOrbits

/-! # The primitive root in the cyclic coordinates of Example 4E.13 -/
namespace TYSemigroups.TYBicharacter.Cyclic
noncomputable section
open Multiplicative
variable {n : ℕ} [NeZero n]
local notation "G" => Multiplicative (ZMod n)

omit [NeZero n] in
private theorem gen_pow_eq_one (a : ℕ) : generator n ^ a = 1 ↔ n ∣ a := by
  rw [← Multiplicative.toAdd.injective.eq_iff]
  simp [generator, nsmul_eq_mul, ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem primitive_generator (χ : TYBicharacter G ℂ) :
    IsPrimitiveRoot (χ.value (generator n) (generator n)) n := by
  have hg : generator n ^ n = 1 := (gen_pow_eq_one n).2 dvd_rfl
  have hp (a : ℕ) : χ.value (generator n^a) (generator n) =
      χ.value (generator n) (generator n)^a := by simp [value]
  refine ⟨by rw [← hp, hg, value_one_left], ?_⟩
  intro a h
  apply (gen_pow_eq_one _).1
  by_contra ne
  obtain ⟨b,hb⟩ := χ.nondegenerate _ ne
  apply hb
  apply Units.ext
  change χ.value (generator n ^ a) b = 1
  obtain ⟨b,rfl⟩ : ∃ j, b = generator n ^ j := ⟨_,(generator_pow_val b).symm⟩
  rw [generator_entry, pow_mul, h, one_pow]

theorem exists_pairing_of_primitive {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ∃ χ : TYBicharacter G ℂ, χ.value (generator n) (generator n) = ω := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨χ⟩ := TYBicharacter.nonempty_of_card_ne_zero G ℂ hn
  have hχ := primitive_generator χ
  obtain ⟨j,hj,eq⟩ := hχ.eq_pow_of_pow_eq_one hω.pow_eq_one
  have cop : j.Coprime n := (hχ.pow_iff_coprime (NeZero.pos n) j).1 (eq.symm ▸ hω)
  refine ⟨rescale χ (ZMod.unitOfCoprime j cop),?_⟩
  rw [rescale_generator, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hj, eq]

/-- With any prescribed primitive root ω, the unit u indexes the actual
pairing with values ω^(u i j) on the generator powers i and j. -/
def unitParameters (ω : ℂ) (hω : IsPrimitiveRoot ω n) : (ZMod n)ˣ ≃ TYBicharacter G ℂ :=
  bicharacterEquivUnits (exists_pairing_of_primitive hω).choose

theorem unitParameters_value (ω : ℂ) (hω : IsPrimitiveRoot ω n) (u : (ZMod n)ˣ) (i j : ℕ) :
    (unitParameters ω hω u).value (generator n^i) (generator n^j) =
      ω ^ ((u : ZMod n).val*(i*j)) := by
  rw [generator_entry]
  change (rescale _ u).value _ _ ^ _ = _
  rw [rescale_generator, (exists_pairing_of_primitive hω).choose_spec, ← pow_mul]

end
end TYSemigroups.TYBicharacter.Cyclic
