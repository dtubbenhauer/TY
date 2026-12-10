import TYSemigroups.TYCyclicBicharacters

/-! # Square classes of the cyclic bicharacter exponent -/
namespace TYSemigroups.TYBicharacter.Cyclic
noncomputable section
open Multiplicative
variable {n : ℕ} [NeZero n]
local notation "G" => Multiplicative (ZMod n)

omit [NeZero n] in
private theorem ext_value {χ ψ : TYBicharacter G ℂ}
    (h : ∀ a b, χ.value a b = ψ.value a b) : χ=ψ := by
  have hp := MonoidHom.ext (M:=G) fun a => MonoidHom.ext fun b => Units.ext (h a b)
  cases χ
  cases ψ
  cases hp
  rfl

private theorem value_slide (χ : TYBicharacter G ℂ) (a b : G) (w : (ZMod n)ˣ) :
    χ.value a (relabelUnit w b) = χ.value (relabelUnit w a) b := by
  simp [value, relabelUnit_pow]

omit [NeZero n] in
private theorem triple_action (v w : (ZMod n)ˣ) (a : G) :
    relabelUnit w (relabelUnit v (relabelUnit w a)) = relabelUnit (v*w^2) a := by
  apply toAdd.injective
  change (w : ZMod n)*((v : ZMod n)*((w : ZMod n)*a.toAdd)) = ((v*w^2 : (ZMod n)ˣ) : ZMod n)*a.toAdd
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

theorem pullback_rescale (χ : TYBicharacter G ℂ) (v w : (ZMod n)ˣ) :
    (rescale χ v).pullbackEquiv (relabelUnit w) = rescale χ (v*w^2) := by
  apply ext_value
  intro a b
  change χ.value (relabelUnit v (relabelUnit w a)) (relabelUnit w b) = χ.value (relabelUnit (v*w^2) a) b
  rw [value_slide, triple_action]

/-- With respect to a fixed perfect cyclic bicharacter, the integer exponents
of two parameters differ by a unit square precisely when they are isometric. -/
theorem rescale_isometry_iff (χ : TYBicharacter G ℂ) (u v : (ZMod n)ˣ) :
    (∃ f : G ≃* G, ∀ a b, (rescale χ v).value (f a) (f b) = (rescale χ u).value a b) ↔
    ∃ w : (ZMod n)ˣ, v*w^2=u := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨residue f, (bicharacterEquivUnits χ).injective ?_⟩
    change rescale χ (v*(residue f)^2) = rescale χ u
    rw [← pullback_rescale, relabel_residue]
    exact ext_value h
  · rintro ⟨w,rfl⟩
    exact ⟨relabelUnit w, fun a b => congrArg (fun P : TYBicharacter G ℂ => P.value a b)
      (pullback_rescale χ v w)⟩

end
end TYSemigroups.TYBicharacter.Cyclic
