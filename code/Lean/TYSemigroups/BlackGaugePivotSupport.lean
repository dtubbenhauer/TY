import TYSemigroups.BlackGaugeTurn
import TYSemigroups.PivotalTensorTest
import TYSemigroups.PivotalDoubleLinear
import Mathlib.Algebra.Group.Units.Equiv

/-! The finite matrix resolutions, linear tensor, and chosen rigidity used
to assemble the pivotal structure on the unit-group block. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace TYSemigroups.BlackGraded.Duality
noncomputable section

def resolution {S k : Type*} [Field k] (M : Space S k) :
    Pivotal.Resolution (Gauge.single (k := k)) M where
  Index := M.ι
  root i := (M.X i).degree
  proj i := fun j _ => (𝟙 M) j i
  incl i := fun _ j => (𝟙 M) i j
  complete := by
    apply Mat_.hom_ext
    intro i j
    have h := congrArg (fun f : End M => f i j) (Category.id_comp (𝟙 M))
    change (∑ l, (𝟙 M) i l ≫ (𝟙 M) l j) = _ at h
    let ev : End M →+ (M.X i ⟶ M.X j) := { toFun := fun f => f i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ _, _) = _
    rw [map_sum]
    simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Mat_.comp_apply, Gauge.single, Mat_.embedding, Fintype.sum_unique]
    exact h

variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "V" => Space S k

def monoidalPreadditive : letI := monoidal ω hω hn; MonoidalPreadditive V := by
  letI := monoidal ω hω hn
  refine ⟨?_,?_,?_,?_⟩
  · intro X Y Z; apply Mat_.hom_ext; intro i j
    exact (Line.tensor_biadditive ω hω).zero_right _
  · intro X Y Z; apply Mat_.hom_ext; intro i j
    exact (Line.tensor_biadditive ω hω).zero_left _
  · intro X Y Z f g; apply Mat_.hom_ext; intro i j
    exact (Line.tensor_biadditive ω hω).add_right _ _ _
  · intro X Y Z f g; apply Mat_.hom_ext; intro i j
    exact (Line.tensor_biadditive ω hω).add_left _ _ _

def monoidalLinear :
    letI := monoidal ω hω hn
    letI := monoidalPreadditive ω hω hn
    MonoidalLinear k V := by
  letI := monoidal ω hω hn
  letI := monoidalPreadditive ω hω hn
  constructor
  · intro X Y Z r f; apply Mat_.hom_ext; intro i j; apply Subtype.ext
    exact mul_left_comm _ _ _
  · intro r Y Z f X; apply Mat_.hom_ext; intro i j; apply Subtype.ext
    exact mul_assoc _ _ _

/-- Specialize to the group of units of any monoid, equipped with the
restriction of its cocycle. No finiteness hypothesis on the group is needed. -/
def groupRigid {G : Type*} [Group G] (ω : G → G → G → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω) :
    letI := monoidal ω hω hn
    RigidCategory (Space G k) := by
  letI := monoidal ω hω hn
  exact {rightDual := fun M => (unitSupportedDuals ω hω hn M fun _ => Group.isUnit _).1
         leftDual := fun M => (unitSupportedDuals ω hω hn M fun _ => Group.isUnit _).2}

end
end TYSemigroups.BlackGraded.Duality
