import TYSemigroups.SixStrandRankOne
import TYSemigroups.RedWeightedBlockTrace

/-! # Closing the three six-strand diagrams of §7F
The scalar is the actual pivotal closure after retraction to the group ideal.
The root of each surviving component is black, so the choice of pivot drops out. -/
namespace TYSemigroups.Diagram.SixStrandPauli
open ComplexOrderTwo RedClock RedBlocks RedSites RedPath RedPowerTrace
noncomputable section
variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    [hτ : Fact ((Fintype.card C₂ : ℂ) * τ^2 = 1)]
local notation "D" => globalRelations I bicharacter τ

private theorem scalar_pair (ρ : Pivotal.Sign ℂ) (t : C₂) (p q : Path C₂ 2) :
    scalar I bicharacter ρ (evenWord 2) (pairUnit I (τ:=τ) t p q) =
      if p=q then 1 else 0 := by
  let j := evenIndexEquiv D 2 t
  change scalar I bicharacter ρ (evenWord 2)
    (RedCells.matrixUnit I bicharacter τ _ (some (I.incl t)) (j p) (j q)) = _
  rw [scalar_matrixUnit]
  by_cases h : p=q <;> simp [h,j.injective.eq_iff]

/-- The values of §7F for the rank-one selector, the off-diagonal tree pair,
and the central root projector. -/
theorem rankOne_closures (ρ : Pivotal.Sign ℂ) (t : C₂) :
    scalar I bicharacter ρ (evenWord 2) (pathProjector I (τ:=τ) t) = 1 ∧
    scalar I bicharacter ρ (evenWord 2) (forwardPair I (τ:=τ) t) = 0 ∧
    scalar I bicharacter ρ (evenWord 2) (rootProjector D bicharacter 2 t) = 4 := by
  have h : (fun _ : Fin 2 => g) ≠ fun _ => (1:C₂) := fun e => g_ne_one (congrFun e 0)
  have c : Fintype.card C₂ = 2 := by decide
  rw [pathProjector_eq I hτ.out,forwardPair_eq I hτ.out,scalar_pair,scalar_pair,
    scalar_rootProjector, if_pos rfl,if_neg h,c]
  norm_num

end

section
open CategoryTheory RedPowerTrace IdealRelabelling
variable {S : Type} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    [hτ : Fact ((Fintype.card C₂ : ℂ) * τ^2 = 1)]
local notation "D" => globalRelations I bicharacter τ
local notation "E₀" => closureBoundary I bicharacter (τ := τ)

/-- The same three evaluations before taking a scalar. The target is the
endomorphism space at the local ideal identity, also for proper ideals. -/
theorem rankOne_ambientClosures (ρ : Pivotal.Sign ℂ) (t : C₂) :
    ambientClosure I bicharacter ρ 6 (by decide) (pathProjector I (τ:=τ) t) = 𝟙 E₀ ∧
    ambientClosure I bicharacter ρ 6 (by decide) (forwardPair I (τ:=τ) t) = 0 ∧
    ambientClosure I bicharacter ρ 6 (by decide) (rootProjector D bicharacter 2 t) = (4:ℂ) • 𝟙 E₀ := by
  obtain ⟨hp,hv,hz⟩ := rankOne_closures I (τ:=τ) ρ t
  rw [ambientClosure_eq_scalar,ambientClosure_eq_scalar,ambientClosure_eq_scalar]
  change scalar I bicharacter ρ (evenWord 2) _ • 𝟙 E₀ = _ ∧
    scalar I bicharacter ρ (evenWord 2) _ • 𝟙 E₀ = _ ∧
    scalar I bicharacter ρ (evenWord 2) _ • 𝟙 E₀ = _
  simp [hp,hv,hz]
end

end TYSemigroups.Diagram.SixStrandPauli
