import TYSemigroups.BlackGradedComparison
import TYSemigroups.BlackGradedMonoidal
import TYSemigroups.SemigroupalUnit

/-! # The full unit-supported subcategory of the black monoid theory
Forgetting the invertibility witness embeds the category on the group of
units. An object belongs to the essential image exactly when every one
of its homogeneous summands has unit degree. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.UnitSupport
open Semigroupal
noncomputable section
variable {S k : Type*} [Monoid S] [Field k]

def forgetLine : Line Sˣ k ⥤ Line S k where
  obj X := ⟨↑X.degree⟩
  map f := ⟨f.val, fun h => f.property (fun e => h (congrArg Units.val e))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "F" => forgetLine (S:=S) (k:=k)
instance : (F).Full where
  map_surjective f := ⟨⟨f.val, fun h => f.property (fun e => h (Units.ext e))⟩,rfl⟩
instance : (F).Faithful where
  map_injective {X Y} _ _ h := Subtype.ext (congrArg (fun f : (F).obj X ⟶ (F).obj Y => f.val) h)
instance : (F).Additive where map_add := by intros; rfl
instance : (F).Linear k where map_smul := by intros; rfl

def forget : Space Sˣ k ⥤ Space S k := entryFunctor (F)
local notation "G" => forget (S:=S) (k:=k)
instance : (G).Full := inferInstanceAs (entryFunctor (F)).Full
instance : (G).Faithful := inferInstanceAs (entryFunctor (F)).Faithful
instance : (G).Additive := inferInstanceAs (entryFunctor (F)).Additive
instance : (G).Linear k := inferInstanceAs ((entryFunctor (F)).Linear k)

/-- Full and faithful inclusion has precisely the unit-supported sums as its
essential image, irrespective of the presentation of a sum by isomorphic
matrices. -/
theorem essentialImage_iff (X : Space S k) :
    (G).essImage X ↔ ∀ i : X.ι, IsUnit (X.X i).degree := by
  constructor
  · rintro ⟨Y,⟨e⟩⟩ i
    by_contra bad
    have van (j : Y.ι) : e.inv i j = 0 := by
      apply Subtype.ext
      exact (e.inv i j).property (fun eq => bad ⟨(Y.X j).degree,eq.symm⟩)
    have h := congrArg (fun f : X ⟶ X => f i i) e.inv_hom_id
    change (e.inv ≫ e.hom) i i = (𝟙 X) i i at h
    rw [Mat_.comp_apply,Mat_.id_apply_self] at h
    simp only [van,Limits.zero_comp,Finset.sum_const_zero] at h
    exact zero_ne_one (congrArg Subtype.val h)
  · intro h
    let Y : Space Sˣ k := ⟨X.ι,fun i => ⟨(h i).unit⟩⟩
    refine ⟨Y,⟨Diagram.permuteIso (Equiv.refl X.ι) (fun i => Line.unitIso ?_ 1)⟩⟩
    exact (h i).unit_spec

variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

def restricted (a b c : Sˣ) := ω a b c

include hω in
theorem restricted_cocycle : BlackCocycle.IsCocycle (restricted ω) := fun a b c d => hω a b c d

theorem restricted_normalized (hn : BlackCocycle.Normalized ω) : BlackCocycle.Normalized (restricted ω) :=
  ⟨fun _ _ => hn.1 _ _, fun _ _ => hn.2.1 _ _,fun _ _ => hn.2.2 _ _⟩

def lineComparison :
    (Line.semigroupal (restricted ω) (restricted_cocycle ω hω)).Comparison (Line.semigroupal ω hω) (F) where
  μ _ _ := Iso.refl _
  natural _ _ := by simp; rfl
  assoc _ _ _ := by apply Subtype.ext; change (1*1)*(1*_)=_*((1*1)*1); simp; rfl

def comparison :
    (semigroupal (restricted ω) (restricted_cocycle ω hω)).Comparison (semigroupal ω hω) (G) :=
  (lineComparison ω hω).onSums _ _

/-- The tensor and unit comparisons on the embedding of the category on Sˣ. -/
def monoidalForget (hn : BlackCocycle.Normalized ω) :
    letI := monoidal (restricted ω) (restricted_cocycle ω hω) (restricted_normalized ω hn)
    letI := monoidal ω hω hn
    (G).CoreMonoidal := by
  letI := monoidal (restricted ω) (restricted_cocycle ω hω) (restricted_normalized ω hn)
  letI := monoidal ω hω hn
  let c : (ofMonoidal (Space Sˣ k)).Comparison (ofMonoidal (Space S k)) (G) := comparison ω hω
  exact c.withUnit (Iso.refl _)

end
end TYSemigroups.BlackGraded.UnitSupport
