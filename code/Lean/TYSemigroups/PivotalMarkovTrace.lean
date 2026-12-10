import TYSemigroups.RedPowerClosure
import TYSemigroups.RedOrderedTrace

/-! Proposition 7G.1 with a pivotal structure as input.
The ambient closure below takes the actual coupon and uses the given
monoidal natural isomorphism on its local representative. -/
open CategoryTheory
namespace TYSemigroups.Diagram.RedPowerTrace
open ErasedWord IdealRelabelling RedSites

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [h : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => h.out
local notation "D" => globalRelations I χ τ
local notation "e" => closureBoundary I χ (τ := τ)
variable (j : LocalPivotalStructure χ (τ := τ) h.out)
local notation "p" => localPivotalEquiv χ H j

/-- Full closure in End(e), with the actual input pivot on the local diagrams. -/
noncomputable def closureOfPivot (n : ℕ) (hn : 0 < n) (f : EndWord D (Word.redPower n hn)) : e ⟶ e :=
  let X : Diagram.Object D := ⟨Word.redPower n hn⟩
  let Y := (includeCoupon χ (τ := τ)).obj (((retractIdeal I).functor χ τ H).obj X)
  let i := ambientPowerIso I χ (τ := τ) n hn
  includedRightTrace I χ j (X := (sumInclusion I χ H).toEssImage.obj Y)
    (i.hom ≫ (Mat_.embedding _).map (X := X) (Y := X) f ≫ i.inv)

theorem closureOfPivot_eq (n : ℕ) (hn : 0 < n) (f : EndWord D (Word.redPower n hn)) :
    closureOfPivot I χ j n hn f = ambientClosure I χ p n hn f := by
  simp only [ambientClosure, idealRightTrace, Equiv.symm_apply_apply]
  rfl

/-- Scalar of the closure with j, divided by the n-th power of its red dimension. -/
noncomputable abbrev normalizedOfPivot (n : ℕ) (hn : 0 < n) :
    EndWord D (Word.redPower n hn) →ₗ[k] k := normalized I χ p n hn

/-- Read the scalar of the closure with the supplied natural isomorphism
at the literal ideal identity strand, then divide by the red dimension. -/
theorem normalizedOfPivot_apply (n : ℕ) (hn : 0 < n) (f : EndWord D (Word.redPower n hn)) :
    normalizedOfPivot I χ j n hn f =
      RedCells.rootEndEquiv I χ τ H (some I.localUnit)
        (closureOfPivot I χ j n hn f PUnit.unit PUnit.unit) / (Pivotal.redDimension p τ)^n := by
  rw [closureOfPivot_eq]
  exact normalized_ambientClosure I χ p n hn f

open scoped Classical in
omit [Fintype S] in
theorem normalizedOfPivot_ordered (n : ℕ) (hn : 0 < n) (v : Fin (n-1) → A) :
    normalizedOfPivot I χ j n hn (powerOrderedWord D χ n hn v) =
      if ∀ i, v i = 1 then 1 else 0 := by
  classical
  rw [normalizedOfPivot, normalized_powerOrderedWord, Fintype.prod_boole]
  split_ifs <;> rfl

open scoped Classical in
theorem normalizedOfPivot_basis (n : ℕ) (hn : 2 ≤ n) (v : Fin (n-1) → A) :
    normalizedOfPivot I χ j n (by omega) (powerOrderedBasis I χ H n hn v) =
      if ∀ i, v i = 1 then 1 else 0 := normalized_powerOrderedBasis I χ p n hn v

theorem normalizedOfPivot_last_site (n : ℕ) (hn : 0 < n) (f : EndWord D (Word.redPower n hn)) (b : A) :
    normalizedOfPivot I χ j (n+1) (Nat.zero_lt_succ n) (appendRed I χ n hn f * lastChannel I χ n hn b) =
      (Fintype.card A : k)⁻¹ * normalizedOfPivot I χ j n hn f :=
  normalized_last_site I χ p n hn f b

end TYSemigroups.Diagram.RedPowerTrace
