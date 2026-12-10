import TYSemigroups.SemigroupalBraiding

/-! Both directions of transport through a strong semigroupal equivalence.
This also proves uniqueness of the crossing in diagram coordinates. -/
open CategoryTheory
namespace TYSemigroups.Semigroupal
variable {C D : Type*} [Category C] [Category D] {P : Semigroupal C} {Q : Semigroupal D}
variable (E : P.Equivalence Q)
local notation "F" => E.underlying.functor
local notation "G" => E.underlying.inverse
local notation "μ" => E.comparison.μ
local notation "ν" => E.inverseTensorIso
local notation "η" => E.underlying.unitIso
local notation "ε" => E.underlying.counitIso

noncomputable def Equivalence.backward : Q.Equivalence P where
  underlying := E.underlying.symm
  comparison := E.inverseComparison

@[reassoc] theorem Equivalence.pull_app (c : Q.Crossing) (X Y : C) :
    (μ X Y).hom ≫ (F).map ((E.pullCrossing c).app X Y).hom =
      (c.app ((F).obj X) ((F).obj Y)).hom ≫ (μ Y X).hom := by
  simp [Equivalence.pullCrossing]

theorem Equivalence.pullCrossing_injective : Function.Injective E.pullCrossing := by
  intro b c h
  have agree (U V : C) : (b.app ((F).obj U) ((F).obj V)).hom = (c.app ((F).obj U) ((F).obj V)).hom := by
    apply (cancel_mono (μ V U).hom).mp
    rw [← E.pull_app, ← E.pull_app, h]
  apply Crossing.ext
  funext X Y
  apply Iso.ext
  apply (cancel_epi (Q.tensorCongr ((ε).app X) ((ε).app Y)).hom).mp
  erw [tensorCongr_hom, b.natural ((ε).hom.app X) ((ε).hom.app Y), c.natural ((ε).hom.app X) ((ε).hom.app Y), agree]
  rfl

theorem Equivalence.pull_backward (c : P.Crossing) :
    E.pullCrossing (E.backward.pullCrossing c) = c := by
  apply Crossing.ext
  funext X Y
  apply Iso.ext
  apply (F).map_injective
  apply (cancel_epi (μ X Y).hom).mp
  rw [E.pull_app]
  apply (G).map_injective
  apply (cancel_epi (ν ((F).obj X) ((F).obj Y)).hom).mp
  apply (cancel_epi (P.tensorCongr ((η).app X) ((η).app Y)).hom).mp
  simp only [tensorCongr_hom, Functor.map_comp]
  rw [← Category.assoc (ν _ _).hom]
  have m := E.backward.pull_app c ((F).obj X) ((F).obj Y)
  change (ν _ _).hom ≫ (G).map _ = (c.app _ _).hom ≫ (ν _ _).hom at m
  rw [m]
  simp only [Category.assoc]
  erw [← Category.assoc, c.natural ((η).hom.app X) ((η).hom.app Y), Category.assoc, E.unit_tensor]
  erw [← Category.assoc _ ((G).map (μ X Y).hom) _, ← Category.assoc, E.unit_tensor]
  exact (η).hom.naturality (c.app X Y).hom

/-- The equivalence is on actual natural isomorphisms with both hexagons.
It identifies crossings before quotienting by any gauge equivalences. -/
noncomputable def Equivalence.braidingEquiv : Q.Braiding ≃ P.Braiding where
  toFun := E.pullBraiding
  invFun := E.backward.pullBraiding
  right_inv c := by
    apply Braiding.ext
    exact congrArg Crossing.app (E.pull_backward c.toCrossing)
  left_inv c := by
    apply Braiding.ext
    exact congrArg Crossing.app (E.pullCrossing_injective (E.pull_backward (E.pullCrossing c.toCrossing)))

end TYSemigroups.Semigroupal
