import TYSemigroups.BinaryHomDimension
import TYSemigroups.MonoidWords
import TYSemigroups.AdjoinedUnit
import Mathlib.Algebra.Group.PUnit

/-!
# Example 5E.4

The two-element monoid is obtained by adjoining a new identity to the trivial
group. Its old group identity is the allowed output of the red-red vertex.
-/

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)

/-- A proper group ideal cannot have the ambient identity as its local unit. -/
theorem localUnit_ne_one_of_proper {B M : Type*} [Group B] [Monoid M]
    (J : GroupIdeal B M) (hJ : ¬ Function.Surjective J.incl) : J.localUnit ≠ 1 := by
  intro h
  apply hJ
  intro s
  exact ⟨J.retraction s, by rw [J.incl_retraction, h, mul_one]⟩

/-- Erasure retains the single strand of the identity of every proper group ideal. -/
theorem strand_localUnit_of_proper {B M : Type*} [Group B] [Monoid M]
    (J : GroupIdeal B M) (hJ : ¬ Function.Surjective J.incl) :
    strand (some J.localUnit) =
      [⟨some J.localUnit, fun e => localUnit_ne_one_of_proper J hJ (Option.some.inj e)⟩] :=
  strand_nonunit _

include hτ

open scoped Classical in
/-- The empty word contributes a channel to two red letters exactly when the
identity of the ideal coincides with the ambient global identity. -/
theorem finrank_empty_twoRed :
    Module.finrank k (Hom (globalRelations I χ τ) ([] : ErasedWord S)
      (strand none ++ strand none)) = if I.localUnit = 1 then 1 else 0 := by
  classical
  rw [strand_nonunit (show (none : Option S) ≠ some 1 by simp)]
  change Module.finrank k (Diagram.Hom _ (.one (some 1)) ((Word.one none).append (.one none))) = _
  rw [finrank_strand_to_pair I χ hτ]
  have iff : some (1 : S) ∈ outputs I none none ↔ I.localUnit = 1 := by
    simp only [outputs, FusionRules.simple, Multiset.mem_toFinset, Multiset.mem_map,
      Finset.mem_val, Finset.mem_univ, true_and, Option.some.injEq]
    constructor
    · rintro ⟨a,ha⟩
      have eq := I.localUnit_mul_incl a
      rwa [ha, mul_one] at eq
    · exact fun h => ⟨1,h⟩
  simp [iff]

/-- The ideal identity, considered as a reduced strand, always has precisely
one inclusion into the two-red word. -/
theorem finrank_localUnit_twoRed :
    Module.finrank k (Hom (globalRelations I χ τ) (strand (some I.localUnit))
      (strand none ++ strand none)) = 1 := by
  classical
  rw [strand_nonunit (show (none : Option S) ≠ some 1 by simp)]
  change Module.finrank k (Diagram.Hom _ (rep (strand (some I.localUnit)))
    ((Word.one none).append (.one none))) = 1
  let d (U : Word S) := Module.finrank k (Diagram.Hom (globalRelations I χ τ) U
    ((Word.one none).append (.one none)))
  change d (rep (strand (some I.localUnit))) = 1
  rw [rep_strand]
  change Module.finrank k (Diagram.Hom _ (.one (some I.localUnit)) ((Word.one none).append (.one none))) = 1
  rw [finrank_strand_to_pair I χ hτ]
  have h : some I.localUnit ∈ outputs I none none := by
    simp [outputs, FusionRules.simple, GroupIdeal.localUnit]
  simp [h]

end TYSemigroups.Diagram.ErasedWord

namespace TYSemigroups.Diagram.Example5E4

abbrev A := PUnit.{1}
abbrev S := WithOne A
open scoped AdjoinedUnit

/-- The nonidentity idempotent of the two-element monoid. -/
def e : S := ↑(1 : A)

theorem e_ne_one : e ≠ 1 := WithOne.coe_ne_one

theorem e_mul_e : e * e = e := by
  change ((↑((1 : A) * 1)) : S) = ↑(1 : A)
  rw [one_mul]

theorem two_labels (s : S) : s = 1 ∨ s = e := by
  induction s using WithOne.recOneCoe with
  | one => exact Or.inl rfl
  | coe a => exact Or.inr (congrArg (fun a : A => (↑a : S)) (Subsingleton.elim a 1))

variable (k : Type*) [Field k]

/-- Unique bicharacter on the trivial group, over an arbitrary field. -/
def bicharacter : TYBicharacter A k where
  pairing := 1
  symmetric _ _ := rfl
  nondegenerate a h := False.elim (h (Subsingleton.elim a 1))

theorem normalization : (Fintype.card A : k) * (1 : k)^2 = 1 := by simp [A]

def groupIdeal : GroupIdeal A S := AdjoinedUnit.ideal A

local notation "D" => globalRelations groupIdeal (bicharacter k) 1

/-- The two red letters in the reduced-word category. -/
def mm : ErasedWord S := [⟨none,by simp⟩, ⟨none,by simp⟩]

/-- The proper ideal identity survives global-unit erasure. -/
def localStrand : ErasedWord S := [⟨some e,fun h => e_ne_one (Option.some.inj h)⟩]

/-- Erasing the global unit leaves the proper ideal identity as a single strand. -/
theorem strand_local : ErasedWord.strand (some e) = localStrand :=
  ErasedWord.strand_nonunit (fun h => e_ne_one (Option.some.inj h))

theorem empty_to_mm_of_normalized (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1) :
    Module.finrank k (ErasedWord.Hom (globalRelations groupIdeal χ τ) ([] : ErasedWord S) mm) = 0 := by
  classical
  change Module.finrank k (Hom _ (.one (some 1)) ((Word.one none).append (.one none))) = 0
  rw [finrank_strand_to_pair groupIdeal χ hτ]
  simp [outputs, FusionRules.simple, groupIdeal, AdjoinedUnit.ideal, A]

theorem local_to_mm_of_normalized (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1) :
    Module.finrank k (ErasedWord.Hom (globalRelations groupIdeal χ τ) localStrand mm) = 1 := by
  classical
  change Module.finrank k (Hom _ (.one (some e)) ((Word.one none).append (.one none))) = 1
  rw [finrank_strand_to_pair groupIdeal χ hτ]
  have h : some e ∈ outputs groupIdeal none none := by
    simp [outputs, FusionRules.simple, groupIdeal, AdjoinedUnit.ideal, e]
  simp [h]

theorem empty_to_mm :
    Module.finrank k (ErasedWord.Hom D ([] : ErasedWord S) mm) = 0 :=
  empty_to_mm_of_normalized k (bicharacter k) (normalization k)

theorem local_to_mm :
    Module.finrank k (ErasedWord.Hom D localStrand mm) = 1 :=
  local_to_mm_of_normalized k (bicharacter k) (normalization k)

end TYSemigroups.Diagram.Example5E4
