import TYSemigroups.TYClassSpace
import TYSemigroups.TYCyclicResidues
import TYSemigroups.TYCyclicRoots

/-! # Examples 4E.12–13 in the presented categories
The quotient ranges over realizations, and its relation allows all linear
strong monoidal equivalences.
-/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
open TYBicharacter.Cyclic
noncomputable section
variable {n : ℕ} [NeZero n]
local notation "G" => Multiplicative (ZMod n)

theorem classify_cyclic (χ ψ : TYBicharacter G ℂ) (τ σ : ℂ)
    (h : (Fintype.card G : ℂ)*τ^2=1) (h' : (Fintype.card G : ℂ)*σ^2=1) :
    Equivalent (diagram χ τ h) (diagram ψ σ h') ↔ σ=τ ∧
      ∃ u : (ZMod n)ˣ, ψ.value (generator n) (generator n)^((u : ZMod n).val^2) =
        χ.value (generator n) (generator n) := by
  unfold Equivalent
  rw [classifyData, ← isometry_iff]
  constructor
  · rintro ⟨f,hχ,hτ⟩; exact ⟨hτ,f,hχ⟩
  · rintro ⟨hτ,f,hχ⟩; exact ⟨f,hχ,hτ⟩


/-- The test in the paper's exponent notation, with its specified root ω. -/
theorem classify_cyclic_exponents (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (u v : (ZMod n)ˣ) (τ σ : ℂ) (h : (Fintype.card G : ℂ)*τ^2=1)
    (h' : (Fintype.card G : ℂ)*σ^2=1) :
    Equivalent (diagram (unitParameters ω hω u) τ h) (diagram (unitParameters ω hω v) σ h') ↔
      σ=τ ∧ ∃ w : (ZMod n)ˣ, v*w^2=u := by
  let χ := (exists_pairing_of_primitive hω).choose
  change Equivalent (diagram (rescale χ u) τ h) (diagram (rescale χ v) σ h') ↔ _
  unfold Equivalent
  rw [classifyData, ← rescale_isometry_iff χ u v]
  constructor
  · rintro ⟨f,hχ,hτ⟩; exact ⟨hτ,f,hχ⟩
  · rintro ⟨hτ,f,hχ⟩; exact ⟨f,hχ,hτ⟩

theorem inverse_inequivalent_three (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (τ : ℂ) (h : (Fintype.card (Multiplicative (ZMod 3)) : ℂ)*τ^2=1) :
    ¬Equivalent (diagram (unitParameters ω hω 1) τ h) (diagram (unitParameters ω hω (-1)) τ h) := by
  rw [classify_cyclic_exponents, squares_three]
  rintro ⟨_,eq⟩
  exact (by decide : tagThree 1 ≠ tagThree (-1)) eq

theorem exponents_one_four_equivalent_five (ω : ℂ) (hω : IsPrimitiveRoot ω 5)
    (τ : ℂ) (h : (Fintype.card (Multiplicative (ZMod 5)) : ℂ)*τ^2=1) :
    Equivalent (diagram (unitParameters ω hω 1) τ h)
      (diagram (unitParameters ω hω (ZMod.unitOfCoprime 4 (by decide))) τ h) := by
  apply (classify_cyclic_exponents ..).2
  exact ⟨rfl, ZMod.unitOfCoprime 2 (by decide), by decide⟩

private def orbitEquivTag {T : Type*} (χ : TYBicharacter G ℂ)
    (tag : (ZMod n)ˣ → T) (surj : Function.Surjective tag)
    (test : ∀ u v : (ZMod n)ˣ, (∃ w : (ZMod n)ˣ, v*w^2=u) ↔ tag u=tag v) :
    Quotient (bicharacterIsometry G ℂ) ≃ T := by
  let e : Quotient (Setoid.ker tag) ≃ Quotient (bicharacterIsometry G ℂ) :=
    Quotient.congr (bicharacterEquivUnits χ) (fun u v => (test u v).symm.trans
      (rescale_isometry_iff χ u v).symm)
  exact e.symm.trans (Setoid.quotientKerEquivOfSurjective tag surj)

private theorem complexData (n : ℕ) [NeZero n] :
    ∃ (_ : TYBicharacter (Multiplicative (ZMod n)) ℂ),
      Nonempty (NormalizedScalar (Multiplicative (ZMod n)) ℂ) := by
  obtain ⟨χ,t,h⟩ := (TYBicharacter.normalizedData_nonempty_iff (Multiplicative (ZMod n)) ℂ).2
    (by exact_mod_cast Fintype.card_ne_zero)
  exact ⟨χ,⟨⟨t,h⟩⟩⟩

/-- The two classes at order two come from the two normalizations. -/
theorem card_cyclic_two :
    Nat.card (Quotient (linearMonoidalSetoid (Multiplicative (ZMod 2)) ℂ)) = 2 := by
  obtain ⟨χ,⟨t⟩⟩ := complexData 2
  let e := orbitEquivTag χ (fun _ => ()) (fun _ => ⟨1,rfl⟩)
    (fun u v => iff_of_true (squares_two u v) rfl)
  rw [card_classes _ _ t, Nat.card_congr e]
  norm_num [ringChar.eq_zero]

/-- Two square orbits and two normalizations at order three. -/
theorem card_cyclic_three :
    Nat.card (Quotient (linearMonoidalSetoid (Multiplicative (ZMod 3)) ℂ)) = 4 := by
  obtain ⟨χ,⟨t⟩⟩ := complexData 3
  rw [card_classes _ _ t, Nat.card_congr (orbitEquivTag χ tagThree tagThree_surjective squares_three)]
  norm_num [ringChar.eq_zero]

/-- At order five the exponent orbits are {1,4} and {2,3}. -/
theorem card_cyclic_five :
    Nat.card (Quotient (linearMonoidalSetoid (Multiplicative (ZMod 5)) ℂ)) = 4 := by
  obtain ⟨χ,⟨t⟩⟩ := complexData 5
  rw [card_classes _ _ t, Nat.card_congr (orbitEquivTag χ tagFive tagFive_surjective squares_five)]
  norm_num [ringChar.eq_zero]

end
end TYSemigroups.TYChannels.Realization
