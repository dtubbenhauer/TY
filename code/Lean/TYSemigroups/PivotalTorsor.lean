import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! Translation by a fixed monoidal natural isomorphism. -/

namespace TYSemigroups.Pivotal

open CategoryTheory

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- All monoidal natural isomorphisms of the specified functors. -/
abbrev MonIso (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] :=
  {j : F ≅ G // NatTrans.IsMonoidal j.hom}

/-- Postcomposition with a fixed monoidal isomorphism identifies monoidal
automorphisms with the full set of monoidal isomorphisms between the functors. -/
def translate {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (p : MonIso F G) :
    MonIso F F ≃ MonIso F G where
  toFun q := by
    letI := p.property
    letI := q.property
    exact ⟨q.val ≪≫ p.val, inferInstanceAs (NatTrans.IsMonoidal (q.val.hom ≫ p.val.hom))⟩
  invFun q := by
    letI := p.property
    letI := q.property
    exact ⟨q.val ≪≫ p.val.symm, inferInstanceAs (NatTrans.IsMonoidal (q.val.hom ≫ p.val.inv))⟩
  left_inv q := by
    apply Subtype.ext
    apply Iso.ext
    simp
  right_inv q := by
    apply Subtype.ext
    apply Iso.ext
    simp

@[simp] theorem translate_hom_app {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (p : MonIso F G) (q : MonIso F F) (X : C) :
    ((translate p q).val.hom.app X) = q.val.hom.app X ≫ p.val.hom.app X := rfl

end TYSemigroups.Pivotal
