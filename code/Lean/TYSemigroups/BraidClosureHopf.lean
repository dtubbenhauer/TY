import TYSemigroups.BraidClosure
import TYSemigroups.HopfLinks

/-! Compare the drawn double bend in the positive ambient quotient with the
categorical local trace. In particular the zero-self-framed Hopf link of §8E
is the two-crossing two-strand closure of §8F. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.BraidClosure

open Braiding BlackStrand RedPowerTrace RedSites ThreeRedTrees PivotalClosure ErasedWord

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "D" => globalRelations I χ τ
local notation "J" => GroupIdeal.whole A
local notation "m" => simpleSum J χ (τ := τ) none
local notation "e" => Word.one (some I.localUnit)
attribute [local instance] Braiding.reducedMonoidal

private noncomputable def pairClosureLinear (ρ : Pivotal.Sign k) :
    B D 0 →ₗ[k] Hom D e e := by
  let redClose : Hom D red red →ₗ[k] Hom D e e := {
    toFun := closeRed I χ (ρ.val : k)
    map_add' _ _ := by simp only [closeRed, map_add, LinearMap.add_apply]
    map_smul' := closeRed_smul I χ (ρ.val : k) }
  exact redClose.comp (partialPairLinear I χ (ρ.val : k))

/-- For every two-red endomorphism the drawn two bends give the same value
as the pivotal trace with local unit at the ideal identity. -/
theorem closePair_eq_trace (ρ : Pivotal.Sign k) (f : B D 0) :
    closePair I χ (ρ.val : k) f =
      scalar I χ ρ _ f • ofRaw D (.id e) := by
  let L := pairClosureLinear I χ (τ := τ) ρ
  change L f = _
  rw [← diagonal_binarySpectrum I χ H f, diagonal, map_sum, map_sum]
  have he (a : A) : L (binary D a) = ofRaw D (.id e) :=
    closePair_binaryProjector I χ H _ (Pivotal.val_sq ρ) a
  have hscalar (a : A) : scalar I χ ρ (word 0) (binary D a) = 1 := scalar_projector I χ ρ a
  simp only [map_smul, he, hscalar, smul_eq_mul, mul_one, Finset.sum_smul]

variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)

/-- The (8F.2) traces can also be computed by closing the crossing powers
with explicit fusion and splitting vertices in the unreduced quotient. -/
theorem closePair_power (ρ : Pivotal.Sign k) (z : ℤ) :
    closePair I χ (ρ.val : k) (braidPower I χ c z) =
      value I χ c ρ z • ofRaw D (.id e) := closePair_eq_trace I χ ρ _

/-- No twist is inserted at writhe two: the §8E double-crossing Hopf
closure equals the actual uncorrected §8F braid-closure value. -/
theorem hopf_eq_two (j : LocalPivotalStructure χ H) :
    Hopf.link I χ c j m m = value I χ c (localPivotalEquiv χ H j) 2 • 𝟙 _ := by
  rw [Hopf.link_red_red, value_mod_four, if_neg (by decide : ¬(2:ℤ)%4=0),
    if_neg (by decide : ¬(2:ℤ)%4=1), if_pos (by decide : (2:ℤ)%4=2)]
  simp only [zpow_ofNat]

end TYSemigroups.Diagram.BraidClosure
