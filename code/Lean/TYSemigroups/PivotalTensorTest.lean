import TYSemigroups.PivotalResolution
import TYSemigroups.PivotalDoubleDual
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! Testing a candidate pivot on simple pairs. Tensor compatibility extends along
resolutions of the identity in each input. At the unit its component is forced
by the tensor law and invertibility. -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace TYSemigroups.Pivotal

universe u
variable {C : Type*} [Category C] [MonoidalCategory C]
    {G : C ⥤ C} [G.Monoidal]

/-- Unit coherence follows from the tensor law at the pair of units. -/
theorem unit_of_tensor_unit (j : 𝟭 C ≅ G)
    (h : j.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (j.hom.app (𝟙_ C) ⊗ j.hom.app (𝟙_ C)) ≫ μ G _ _) :
    j.hom.app (𝟙_ C) = ε G := by
  let P := G.obj (𝟙_ C)
  apply (whiskerRight_iff _ _).mp
  apply (cancel_mono (P ◁ j.hom.app (𝟙_ C) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ C)).hom)).mp
  rw [← Category.assoc, ← tensorHom_def, ← Category.assoc, ← h, ← j.hom.naturality]
  rw [← Category.assoc, ← tensorHom_def, tensorHom_def', Category.assoc, ← left_unitality]
  exact (leftUnitor_naturality _).symm

/-- Tensor coherence on a resolving family is sufficient for monoidality of
a natural isomorphism from the identity to a strong monoidal functor. -/
theorem monoidal_of_tensor_on_simples [Preadditive C] [MonoidalPreadditive C]
    {L : Type*} {S : L → C} (R : ∀ X, Resolution.{u} S X) (j : 𝟭 C ≅ G)
    (hs : ∀ t s, j.hom.app (S t ⊗ S s) =
      (j.hom.app (S t) ⊗ j.hom.app (S s)) ≫ μ G _ _) :
    NatTrans.IsMonoidal j.hom := by
  have allPairs (X Y : C) : j.hom.app (X ⊗ Y) = (j.hom.app X ⊗ j.hom.app Y) ≫ μ G _ _ := by
    apply Resolution.ext_map (F := tensorRight Y) R
    intro i
    apply Resolution.ext_map (F := tensorLeft (S ((R X).root i))) R
    intro l
    let f := (R X).incl i
    let g := (R Y).incl l
    change _ ◁ g ≫ f ▷ _ ≫ _ = _ ◁ g ≫ f ▷ _ ≫ _
    simp only [← Category.assoc _ (f ▷ _), ← tensorHom_def']
    have nat {a b : C} (w : a ⟶ b) :
        w ≫ j.hom.app b = j.hom.app a ≫ G.map w := j.hom.naturality w
    rw [nat (f ⊗ g), hs, Category.assoc, ← μ_natural, ← Category.assoc, ← tensor_comp,
      ← nat f, ← nat g, tensor_comp, Category.assoc]
  refine ⟨?_, ?_⟩
  · simpa only [id_ε, Category.id_comp] using unit_of_tensor_unit j (allPairs _ _)
  · intro X Y
    simpa only [id_μ, Category.id_comp] using allPairs X Y

end TYSemigroups.Pivotal
