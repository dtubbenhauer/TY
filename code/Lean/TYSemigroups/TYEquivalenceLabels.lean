import TYSemigroups.CategoricalTYExistence
import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Recognizing the label map of a TY equivalence (Theorem 4E.10)
A red square splits into two or more distinct simple summands, while a black
square is simple. This distinguishes the red label categorically. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
open scoped Classical
noncomputable section
variable {A B k : Type*} [Group A] [Group B] [Fintype A] [Fintype B] [Field k]
variable (M : Realization A k) (N : Realization B k)

theorem simple_label (X : M.C) [Simple X] : ∃! a, Nonempty (X ≅ M.strand a) := by
  obtain ⟨n,t,⟨e⟩⟩ := M.decomposes X
  let Y := fun i => M.strand (t i)
  haveI : Simple (⨁ Y) := (Simple.iff_of_iso e).mp inferInstance
  have nonzero : ∃ i, biproduct.ι Y i ≠ 0 := by
    by_contra! h
    apply id_nonzero (⨁ Y)
    apply biproduct.hom_ext'
    intro i
    simp [h]
  obtain ⟨i,hi⟩ := nonzero
  haveI := isIso_of_hom_simple hi
  let b := e ≪≫ (asIso (biproduct.ι Y i)).symm
  exact ⟨t i,⟨b⟩,fun _ ⟨d⟩ => M.labels (d.symm ≪≫ b)⟩

theorem redSquare_not_simple [Nontrivial A] : ¬Simple (M.strand none ⊗ M.strand none) := by
  intro hs
  let Y := fun a : A => M.strand (some a)
  haveI : Simple (⨁ Y) := (Simple.iff_of_iso M.redSquare).mp hs
  have allIso (a : A) : IsIso (biproduct.ι Y a) := by
    apply isIso_of_hom_simple
    intro z
    apply id_nonzero (Y a)
    simpa [z] using (biproduct.ι_π_self Y a).symm
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  letI := allIso a
  letI := allIso b
  exact h (Option.some.inj (M.labels ((asIso (biproduct.ι Y a)) ≪≫ (asIso (biproduct.ι Y b)).symm)))

private theorem reflectSimple {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.IsEquivalence] [F.Additive] {x : C} (h : Simple (F.obj x)) : Simple x where
  mono_isIso_iff_nonzero f _ := by
    rw [← isIso_iff_of_reflects_iso f F,h.mono_isIso_iff_nonzero]
    exact not_congr (by rw [← F.map_zero]; exact F.map_injective.eq_iff)

variable (E : M.C ≌ N.C) [E.functor.Additive]

private theorem mapSimple {X : M.C} (h : Simple X) : Simple (E.functor.obj X) := by
  have : Simple (E.inverse.obj (E.functor.obj X)) := (Simple.iff_of_iso (E.unitIso.app X)).mp h
  exact reflectSimple E.inverse this

def labelMap (a : Option A) : Option B := by
  letI := mapSimple M N E (inferInstance : Simple (M.strand a))
  exact (N.simple_label (E.functor.obj (M.strand a))).exists.choose

def labelIso (a : Option A) : E.functor.obj (M.strand a) ≅ N.strand (labelMap M N E a) := by
  letI := mapSimple M N E (inferInstance : Simple (M.strand a))
  exact (N.simple_label (E.functor.obj (M.strand a))).exists.choose_spec.some

theorem labelMap_bijective : Function.Bijective (labelMap M N E) := by
  constructor
  · intro a b h
    exact M.labels (E.functor.preimageIso
      (labelIso M N E a ≪≫ eqToIso (congrArg N.strand h) ≪≫ (labelIso M N E b).symm))
  · intro b
    haveI := reflectSimple E.functor ((Simple.iff_of_iso (E.counitIso.app (N.strand b))).mpr (inferInstance : Simple (N.strand b)))
    obtain ⟨a,⟨d⟩,_⟩ := M.simple_label (E.inverse.obj (N.strand b))
    exact ⟨a,N.labels ((labelIso M N E a).symm ≪≫ E.functor.mapIso d.symm ≪≫ E.counitIso.app _)⟩

variable [E.functor.Monoidal]

private def squareImage (a : Option A) :
    E.functor.obj (M.strand a ⊗ M.strand a) ≅ N.strand (labelMap M N E a) ⊗ N.strand (labelMap M N E a) :=
  (Functor.Monoidal.μIso E.functor _ _).symm ≪≫ (labelIso M N E a ⊗ labelIso M N E a)

theorem labelMap_red [Nontrivial A] : labelMap M N E none = none := by
  cases h : labelMap M N E none with
  | none => rfl
  | some b =>
    have e := squareImage M N E none ≪≫
      eqToIso (congrArg (fun t => N.strand t ⊗ N.strand t) h) ≪≫ N.blackBlack b b
    exact (M.redSquare_not_simple (reflectSimple E.functor ((Simple.iff_of_iso e).mpr inferInstance))).elim

variable [Nontrivial A]

private theorem hasBlackLabel (a : A) : ∃ b : B, labelMap M N E (some a) = some b := by
  cases h : labelMap M N E (some a) with
  | some b => exact ⟨b,rfl⟩
  | none =>
    have z := (labelMap_bijective M N E).1 (h.trans (labelMap_red M N E).symm)
    cases z

def blackLabel (a : A) : B := (hasBlackLabel M N E a).choose

@[simp] theorem labelMap_black (a : A) : labelMap M N E (some a) = some (blackLabel M N E a) :=
  (hasBlackLabel M N E a).choose_spec

def blackIso (a : A) : E.functor.obj (M.strand (some a)) ≅ N.strand (some (blackLabel M N E a)) :=
  labelIso M N E (some a) ≪≫ eqToIso (congrArg N.strand (labelMap_black M N E a))

theorem blackLabel_bijective : Function.Bijective (blackLabel M N E) := by
  constructor
  · intro a b h
    apply Option.some.inj
    apply (labelMap_bijective M N E).1
    simp only [labelMap_black,h]
  · intro b
    obtain ⟨a,ha⟩ := (labelMap_bijective M N E).2 (some b)
    cases a with
    | none => rw [labelMap_red] at ha; cases ha
    | some a => exact ⟨a,Option.some.inj ((labelMap_black M N E a).symm.trans ha)⟩

theorem blackLabel_mul (a b : A) : blackLabel M N E (a*b) = blackLabel M N E a * blackLabel M N E b :=
  Option.some.inj (N.labels ((blackIso M N E (a*b)).symm ≪≫ E.functor.mapIso (M.blackBlack a b).symm
    ≪≫ (Functor.Monoidal.μIso E.functor _ _).symm ≪≫ (blackIso M N E a ⊗ blackIso M N E b)
    ≪≫ N.blackBlack (blackLabel M N E a) (blackLabel M N E b)))

/-- Any additive strong monoidal equivalence of realizations induces a group
isomorphism on the original black labels. Its pointwise diagram identification
is given by blackIso, and the red object is preserved by labelMap_red. -/
def blackGroupEquiv : A ≃* B where
  toEquiv := Equiv.ofBijective (blackLabel M N E) (blackLabel_bijective M N E)
  map_mul' := blackLabel_mul M N E

end
end TYSemigroups.TYChannels.Realization
