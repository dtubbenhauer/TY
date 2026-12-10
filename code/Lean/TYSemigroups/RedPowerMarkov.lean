import TYSemigroups.LocalPowerMarkov
import TYSemigroups.RedTraceRelabelling

/-! Proposition 7G.1, equation (7G.3), for the actual closure on positive
powers in the ambient diagram algebra. -/
namespace TYSemigroups.Diagram.RedPowerTrace
open RedSites IdealRelabelling
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [h : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "D" => globalRelations I χ τ
local notation "G" => retractIdeal I
local notation "N" => (Fintype.card A : k)
variable (ρ : Pivotal.Sign k)
local notation "dₘ" => Pivotal.redDimension ρ τ

omit [Fintype S] in
theorem normalized_pair (b : A) :
    normalized I χ ρ 2 (by decide) (binary D b) = N⁻¹ := by
  rw [normalized_apply, scalar_redRelabel I χ ρ 2 (by decide), redRelabel_binary]
  change localScalar χ ρ ThreeRedTrees.pair (binary (globalRelations (GroupIdeal.whole A) χ τ) b) / dₘ^2 = _
  rw [localScalar_binary χ (τ := τ) ρ b, Pivotal.redDimension_sq h.out, one_div]

omit [Fintype S] in
theorem normalized_last (d : ℕ) (f : B D d) (b : A) :
    normalized I χ ρ (d+3) (by omega) (extend D d f * e D (d+1) (Fin.last (d+1)) b) =
      N⁻¹ * normalized I χ ρ (d+2) (by omega) f := by
  rw [normalized_apply, normalized_apply, scalar_redRelabel I χ ρ (d+3) (by omega),
    redRelabel_mul, redRelabel_extend, redRelabel_last, localScalar_last,
    scalar_redRelabel I χ ρ (d+2) (by omega), ← Pivotal.redDimension_sq h.out ρ]
  rw [show d+3 = (d+2)+1 by omega, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, sq, mul_inv_rev]
  have reorder (x y z : k) : x * z * (x*y) = (x*x) * (z*y) := by ac_rfl
  exact reorder _ _ _

/-- Append one identity strand, also from the first power to the second. -/
noncomputable def appendRed (n : ℕ) (hn : 0<n) :
    EndWord D (Word.redPower n hn) →ₐ[k] EndWord D (Word.redPower (n+1) (by omega)) :=
  (castEnd D (append_redPower hn (by decide : 0<1))).comp (tensorRight D _ _)

/-- Project the last two strands of an (n+1)-strand red word. -/
noncomputable def lastChannel (n : ℕ) (hn : 0<n) (b : A) :
    EndWord D (Word.redPower (n+1) (by omega)) :=
  match n, hn with
  | n+1, _ => e D n (Fin.last n) b

/-- The last-site Markov formula for every n≥1, including arbitrary
endomorphisms of the single red strand. -/
theorem normalized_last_site (n : ℕ) (hn : 0<n) (f : EndWord D (Word.redPower n hn)) (b : A) :
    normalized I χ ρ (n+1) (Nat.zero_lt_succ n) (appendRed I χ n hn f * lastChannel I χ n hn b) =
      N⁻¹ * normalized I χ ρ n hn f := by
  match n, hn with
  | 1, _ =>
    let z := RedCells.rootEndEquiv I χ τ h.out none f
    have hf : f = z • (1 : EndWord D (Word.redPower 1 (by decide))) :=
      ((RedCells.rootEndEquiv I χ τ h.out none).symm_apply_apply f).symm.trans
        (RedCells.rootEndEquiv_symm_apply I χ τ h.out none z)
    rw [hf, map_smul, map_one, smul_mul_assoc, one_mul, map_smul, map_smul, normalized_one]
    change z * normalized I χ ρ 2 _ (binary D b) = _
    rw [normalized_pair, smul_eq_mul, mul_one, mul_comm]
  | d+2, _ => exact normalized_last I χ ρ d f b

end TYSemigroups.Diagram.RedPowerTrace
