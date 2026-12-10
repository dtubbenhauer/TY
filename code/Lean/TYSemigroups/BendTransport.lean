import TYSemigroups.PivotalTransport
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! A strong monoidal functor carries bends across specified identifications
of the strand and unit representatives. -/
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace TYSemigroups.Pivotal.Over
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]

variable {X Y T V : C} {x y t v : D} (a : F.obj X ≅ x) (b : F.obj Y ≅ y)
    (c : F.obj T ≅ t) (d : F.obj V ≅ v)

theorem rightUnit :
    Over (overTensor F a (Functor.Monoidal.εIso F).symm) a (ρ_ X).hom (ρ_ x).hom := by
  simp only [Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_inv, tensorIso_hom, Functor.Monoidal.map_rightUnitor, Category.assoc]
  rw [tensorHom_def', Category.assoc, rightUnitor_naturality]

theorem cup_of_coordinates (p : 𝟙_ C ⟶ X ⊗ Y) (q : 𝟙_ D ⟶ x ⊗ y)
    (h : q ≫ (a.inv ⊗ b.inv) = ε F ≫ F.map p ≫ δ F X Y) :
    Over (Functor.Monoidal.εIso F).symm (overTensor F a b) p q := by
  simp only [Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_inv, tensorIso_hom]
  apply (cancel_epi (ε F)).mp
  simp only [← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
  rw [Category.assoc (ε F) (F.map p), ← h, Category.assoc, ← tensor_comp]
  simp

variable {a b c d}
theorem bendLeft (p : ExactPairing V X) (q : ExactPairing v x)
    (hc : Over (Functor.Monoidal.εIso F).symm (overTensor F d a) p.coevaluation' q.coevaluation')
    {f : X ⊗ Y ⟶ T} {g : x ⊗ y ⟶ t} (hf : Over (overTensor F a b) c f g) :
    Over b (overTensor F d c) (@tensorLeftHomEquiv C _ _ Y V X T p f)
      (@tensorLeftHomEquiv D _ _ y v x t q g) := by
  simpa only [tensorHom_id, id_tensorHom] using
    (Over.leftUnitor b).inv.comp ((hc.tensor (Over.id b)).comp
      ((Over.assoc d a b).comp ((Over.id d).tensor hf)))

theorem bendRight (p : ExactPairing Y V) (q : ExactPairing y v)
    (hc : Over (Functor.Monoidal.εIso F).symm (overTensor F b d) p.coevaluation' q.coevaluation')
    {f : X ⊗ Y ⟶ T} {g : x ⊗ y ⟶ t} (hf : Over (overTensor F a b) c f g) :
    Over a (overTensor F c d) (@tensorRightHomEquiv C _ _ X Y V T p f)
      (@tensorRightHomEquiv D _ _ x y v t q g) := by
  simpa only [tensorHom_id, id_tensorHom] using
    (rightUnit a).inv.comp (((Over.id a).tensor hc).comp
      ((Over.assoc a b d).inv.comp (hf.tensor (Over.id d))))

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem scalar {k : Type*} [Field k] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [F.Linear k] {f : X ⟶ Y} {g : x ⟶ y} (h : Over a b f g) (z : k) :
    Over a b (z • f) (z • g) := by
  simpa [Over, Functor.map_smul, Linear.smul_comp, Linear.comp_smul] using congrArg (z • ·) h

end TYSemigroups.Pivotal.Over
