import TYSemigroups.AbsorptionComparison
import TYSemigroups.BinarySpectrum
import TYSemigroups.IdealRelabelling
import TYSemigroups.FixedTreeBasis
import Mathlib.Data.ZMod.Basic

/-! # The two copies of a black label in Example 3C.8

In any finite TY semigroup the two ways of absorbing the middle strand of
`m s m` determine its image in the group ideal. For the doubled group this
forgets exactly the bit. The two black boundary objects still have zero Hom
between them, although their images under the diagram retraction coincide. -/

open CategoryTheory

namespace TYSemigroups.Diagram.AbsorptionComparison

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- Fuse the middle black strand to the left after undoing its fusion to the right. -/
noncomputable def operator (s : S) : RedSites.B D 0 :=
  (right I χ (τ := τ) s).inv ≫ (left I χ s).hom

include H in
/-- Exact detection by a two-red diagram, including for nonunital semigroups. -/
theorem comparison_eq_iff (s t : S) :
    operator I χ (τ := τ) s = operator I χ t ↔ I.retraction s = I.retraction t := by
  unfold operator
  rw [comparison_eq_clock, comparison_eq_clock, (BlackStrand.binary_clock_injective I χ H).eq_iff,
    inv_inj]

include H in
/-- The action on a named fusion channel of the red pair reads the inverse character. -/
theorem comparison_on_channel (s : S) (a : A) :
    operator I χ (τ := τ) s * RedSites.binary D a =
      (χ.value (I.retraction s) a)⁻¹ • RedSites.binary D a := by
  rw [BlackStrand.mul_binary_eq_spectrum I χ H]
  unfold operator
  rw [comparison_eq_clock, BlackStrand.binarySpectrum_clock,
    TYBicharacter.value_inv_left]

include H in
/-- Closing after inserting one projector reads the corresponding coefficient.
The closed morphism is an endomorphism of the local identity in the original
diagram quotient, for either pivotal sign. -/
theorem close_on_channel (ρ : Pivotal.Sign k) (z : RedSites.B D 0) (a : A) :
    PivotalClosure.closePair I χ (ρ.val : k) (z * RedSites.binary D a) =
      (BlackStrand.binarySpectrum I χ H z a) • ofRaw D (.id (.one (some I.localUnit))) := by
  rw [BlackStrand.mul_binary_eq_spectrum I χ H]
  let c := BlackStrand.binarySpectrum I χ H z a
  change PivotalClosure.closeRed I χ (ρ.val : k)
    (Braiding.partialPairLinear I χ (ρ.val : k) (c • RedSites.binary D a)) = _
  rw [map_smul, PivotalClosure.closeRed_smul]
  exact congrArg (c • ·) (PivotalClosure.closePair_binaryProjector I χ H _ (Pivotal.val_sq ρ) a)

include H in
/-- The family of closed, channel-selected diagrams separates *all*
two-red endomorphisms, including when the ambient category has no tensor unit. -/
theorem equal_iff_closed_channels (ρ : Pivotal.Sign k) (z w : RedSites.B D 0) :
    z = w ↔ ∀ a : A, PivotalClosure.closePair I χ (ρ.val : k) (z * RedSites.binary D a) =
      PivotalClosure.closePair I χ (ρ.val : k) (w * RedSites.binary D a) := by
  refine ⟨fun h => h ▸ fun _ => rfl, fun h => ?_⟩
  apply (BlackStrand.binarySpectrum I χ H).injective
  funext a
  apply (smul_left_injective k (strand_identity_ne_zero I χ τ H (some I.localUnit)))
  exact (close_on_channel I χ H ρ z a).symm.trans ((h a).trans (close_on_channel I χ H ρ w a))

end TYSemigroups.Diagram.AbsorptionComparison

namespace TYSemigroups.Examples.DoubledGroup
open Diagram AbsorptionComparison

section Group
variable (A : Type*) [Group A]

/-- The second coordinate is the multiplicative monoid of the two bits. -/
abbrev Ambient (A : Type*) := A × ZMod 2

def ideal : GroupIdeal A (Ambient A) where
  incl := { toFun a := (a, 0), map_mul' := by intros; simp }
  incl_injective := fun _ _ h => congrArg Prod.fst h
  left_closed s a := ⟨s.1 * a, Prod.ext rfl (mul_zero _).symm⟩
  right_closed a s := ⟨a * s.1, Prod.ext rfl (zero_mul _).symm⟩

@[simp] theorem retract (x : A) (i : ZMod 2) : (ideal A).retraction (x, i) = x := by
  apply (ideal A).incl_injective
  rw [(ideal A).incl_retraction]
  change (x * 1, i * 0) = (x, 0)
  simp

/-- The projected label raised back to the boundary has bit zero. -/
theorem embedded_retraction (x : A) (i : ZMod 2) :
    (ideal A).incl ((ideal A).retraction (x, i)) = (x, 0) := by rw [retract]; rfl

end Group

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations (ideal A) χ τ

include H in
/-- In the doubled group the diagram detects precisely the group coordinate. -/
theorem detects_first_coordinate (x y : A) (i j : ZMod 2) :
    operator (ideal A) χ (τ := τ) (x,i) = operator (ideal A) χ (y,j) ↔ x = y := by
  simp only [comparison_eq_iff (ideal A) χ H, retract]

include H in
/-- Both copies have the same inverse-character coefficient on each red fusion channel. -/
theorem on_channel (x a : A) (i : ZMod 2) :
    operator (ideal A) χ (τ := τ) (x,i) *
      RedSites.binary D a = (χ.value x a)⁻¹ • RedSites.binary D a := by
  simpa only [retract] using comparison_on_channel (ideal A) χ H (x,i) a

include H in
/-- An observer closing the two-red comparison can recover the first coordinate
by varying the channel. The second coordinate is invisible for every pivotal sign. -/
theorem closed_channels_iff (ρ : Pivotal.Sign k) (x y : A) (i j : ZMod 2) :
    (∀ a : A, PivotalClosure.closePair (ideal A) χ (ρ.val : k)
        (operator (ideal A) χ (τ := τ) (x,i) * RedSites.binary D a) =
      PivotalClosure.closePair (ideal A) χ (ρ.val : k)
        (operator (ideal A) χ (y,j) * RedSites.binary D a)) ↔ x = y :=
  (equal_iff_closed_channels (ideal A) χ H ρ _ _).symm.trans (detects_first_coordinate χ H x y i j)

include H in
theorem boundary_hom_zero (x y : A) {i j : ZMod 2} (hij : i ≠ j)
    (f : Hom D (.one (some (x,i))) (.one (some (y,j)))) : f = 0 := by
  apply (fixedTreeBasis (ideal A) χ τ H _ _).repr.injective
  ext p
  obtain ⟨t,p,q⟩ := p
  change FusionProjection (ideal A) (.of (some (x,i))) t at p
  change FusionProjection (ideal A) (.of (some (y,j))) t at q
  cases p
  cases q
  exact (hij rfl).elim

/-- Relabel the actual generating diagrams by dropping the bit at each boundary. -/
def forgetBit : IdealRelabelling (ideal A) (GroupIdeal.whole A) where
  hom := { toFun := Prod.fst, map_mul' := by intros; rfl }
  incl _ := rfl

/-- The faithful retraction fails fullness already between the two copies
of any black strand. The missing map is the identity on their common image. -/
theorem forgetBit_not_full : ¬ ((forgetBit (A := A)).functor χ τ H).Full := by
  let F := (forgetBit (A := A)).functor χ τ H
  let X : Object D := ⟨Word.one (some ((1 : A), (0 : ZMod 2)))⟩
  let Y : Object D := ⟨Word.one (some ((1 : A), (1 : ZMod 2)))⟩
  intro hf
  letI : F.Full := hf
  let ident : F.obj X ⟶ F.obj Y := 𝟙 (F.obj X)
  obtain ⟨f,hf⟩ := F.map_surjective ident
  have hz : f = 0 := boundary_hom_zero χ H 1 1 (by decide : (0 : ZMod 2) ≠ 1) f
  rw [hz, F.map_zero] at hf
  exact strand_identity_ne_zero (GroupIdeal.whole A) χ τ H (some 1) hf.symm

end TYSemigroups.Examples.DoubledGroup
