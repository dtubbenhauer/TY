import TYSemigroups.ChannelAssociatorExtraction
import TYSemigroups.RecouplingPathPentagon

/-! # Equation (4B.2) in the original category
Precompose the two paths around the associator pentagon with a specified
left-comb splitting, then cancel its three binary vertices. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.ChannelAssociator
noncomputable section
variable {L C k : Type*} [Fintype L] [Field k] [IsAlgClosed k] [Category C]
    [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X : L → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    (p : ∀ a b t, X a ⊗ X b ⟶ X t) (i : ∀ a b t, X t ⟶ X a ⊗ X b)

def splitFour (a b c d out e f : L) :
    X out ⟶ ((X a ⊗ X b) ⊗ X c) ⊗ X d :=
  i f d out ≫ ((i e c f ≫ (i a b e ▷ X c)) ▷ X d)

variable (separates : ∀ {a b}, (X a ≅ X b) → a = b)
    (resolve : ∀ a b, ∑ t, p a b t ≫ i a b t = 𝟙 (X a ⊗ X b))
    (active : L → L → L → Prop)
    (same : ∀ a b t, active a b t → i a b t ≫ p a b t = 𝟙 _)
    (other : ∀ a b {t u}, t ≠ u → i a b t ≫ p a b u = 0)

omit [Fintype L] [HasKernels C] [∀ (a : L), Simple (X a)] in
include same other in
theorem splitFour_project [DecidableEq L] (a b c d out e f u v : L)
    (he : active a b e) (hf : active e c f) (ht : active f d out) :
    splitFour X i a b c d out e f ≫ RecouplingPaths.leftFour X p a b c d out u v =
      if u=e ∧ v=f then 𝟙 (X out) else 0 := by
  have h₁ := same _ _ _ he
  have h₂ := same _ _ _ hf
  have h₃ := same _ _ _ ht
  have contract :
      splitFour X i a b c d out e f ≫ RecouplingPaths.leftFour X p a b c d out u v =
      i f d out ≫ ((i e c f ≫ ((i a b e ≫ p a b u) ▷ X c) ≫ p u c v) ▷ X d) ≫ p v d out := by
    simp only [splitFour, RecouplingPaths.leftFour, comp_whiskerRight, Category.assoc]
  rw [contract]
  by_cases eh : u = e
  · subst u
    by_cases fh : v = f
    · subst v; simp [h₁,h₂,h₃]
    · simp [fh,h₁,other e c (Ne.symm fh)]
  · simp [eh,other a b (Ne.symm eh)]

include separates resolve same other in
/-- Cubic and quadratic paths between the two specified boundary trees.
The middle sum is over all labels with inactive binary vertices padded by zero. -/
theorem component_pentagon (a b c d e f j l out : L)
    (he : active a b e) (hf : active e c f) (ht : active f d out) :
    let F := entry (k:=k) X p i
    ∑ h, F b c d l h j * F a h d out f l * F a b c f e h =
       F a b j out e l * F e c d out f j := by
  classical
  let F := entry (k:=k) X p i
  have path := RecouplingPaths.projection_pentagon X p F
    (fusion_change X p i resolve separates) a b c d out j l
  have h := congrArg (fun g => splitFour X i a b c d out e f ≫ g) path
  dsimp only at h
  simp only [Preadditive.comp_sum, Linear.comp_smul, splitFour_project X p i active same other _ _ _ _ _ _ _ _ _ he hf ht] at h
  simp [ite_and, Finset.sum_ite_irrel, smul_ite] at h
  exact smul_left_injective k (id_nonzero (X out)) (by simpa [Finset.sum_smul, F] using h)
end
end TYSemigroups.ChannelAssociator
