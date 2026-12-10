import TYSemigroups.TYEquivalenceLabels

/-! # The label isomorphism for all finite TY groups

A monoidal equivalence preserves the tensor unit. In the one-channel case
this distinguishes both black and red even though both are invertible.
-/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe u v w c d c' d'
variable {A : Type u} {B : Type w} {k : Type v}
    [Group A] [Group B] [Fintype A] [Fintype B] [Field k]
    (M : Realization.{c,d} A k) (N : Realization.{c',d'} B k)
    (E : M.C ≌ N.C) [E.functor.Additive]

include E in
theorem card_labels_eq : Fintype.card A = Fintype.card B := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (labelMap_bijective M N E))
  simpa only [Fintype.card_option, Nat.add_left_cancel_iff, Nat.add_right_cancel_iff] using h

variable [E.functor.Monoidal]

@[simp] theorem labelMap_unit : labelMap M N E (some 1) = some 1 :=
  N.labels ((labelIso M N E (some 1)).symm ≪≫ E.functor.mapIso M.unit ≪≫
    (Functor.Monoidal.εIso E.functor).symm ≪≫ N.unit.symm)

theorem labelMap_red_all : labelMap M N E none = none := by
  classical
  rcases subsingleton_or_nontrivial A with h | h
  · letI : Unique A := uniqueOfSubsingleton 1
    have cardB : Fintype.card B = 1 :=
      (card_labels_eq M N E).symm.trans (Fintype.card_unique)
    haveI : Subsingleton B := (Fintype.card_le_one_iff_subsingleton).1 cardB.le
    cases hred : labelMap M N E none with
    | none => rfl
    | some b =>
      have hb : b = 1 := Subsingleton.elim _ _
      have he := (labelMap_bijective M N E).1
        (hred.trans ((congrArg some hb).trans (labelMap_unit M N E).symm))
      cases he
  · exact labelMap_red M N E

private theorem existsBlack (a : A) : ∃ b : B, labelMap M N E (some a) = some b := by
  cases h : labelMap M N E (some a) with
  | some b => exact ⟨b,rfl⟩
  | none => cases (labelMap_bijective M N E).1 (h.trans (labelMap_red_all M N E).symm)

/-- The image of a black label, also defined for a singleton group. -/
def blackImage (a : A) : B := (existsBlack M N E a).choose

theorem labelMap_some (a : A) : labelMap M N E (some a) = some (blackImage M N E a) :=
  (existsBlack M N E a).choose_spec

def blackImageIso (a : A) : E.functor.obj (M.strand (some a)) ≅ N.strand (some (blackImage M N E a)) :=
  labelIso M N E _ ≪≫ eqToIso (congrArg N.strand (labelMap_some M N E a))

theorem blackImage_bijective : Function.Bijective (blackImage M N E) := by
  constructor
  · intro a b h
    apply Option.some.inj
    apply (labelMap_bijective M N E).1
    rw [labelMap_some, labelMap_some, h]
  · intro b
    obtain ⟨i,hi⟩ := (labelMap_bijective M N E).2 (some b)
    cases i with
    | none => rw [labelMap_red_all] at hi; cases hi
    | some a => exact ⟨a, Option.some.inj ((labelMap_some M N E a).symm.trans hi)⟩

def inducedGroupEquiv : A ≃* B where
  toEquiv := Equiv.ofBijective _ (blackImage_bijective M N E)
  map_mul' a b := Option.some.inj (N.labels ((blackImageIso M N E (a*b)).symm ≪≫
    E.functor.mapIso (M.blackBlack a b).symm ≪≫ (Functor.Monoidal.μIso E.functor _ _).symm ≪≫
    (blackImageIso M N E a ⊗ blackImageIso M N E b) ≪≫ N.blackBlack _ _))

/-- On all simple representatives the induced group isomorphism recovers
the actual image, including the red strand and the unit. -/
def inducedStrandIso (a : Option A) :
    E.functor.obj (M.strand a) ≅ N.strand (a.map (inducedGroupEquiv M N E)) := by
  cases a with
  | none => exact labelIso M N E _ ≪≫ eqToIso (congrArg N.strand (labelMap_red_all M N E))
  | some a => exact blackImageIso M N E a
end
end TYSemigroups.TYChannels.Realization
