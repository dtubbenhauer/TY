import TYSemigroups.PivotalTensorTest
import TYSemigroups.PivotalSimpleTrace

/-! Test the tensor law on a splitting vertex. Use the two mutual
simple pairings on its source and their nested tensor pairing on its target.
The criterion compares actual double mates; the chosen duals can have
different underlying objects. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pair of dual simples with the two specified evaluations. -/
structure Mutual (C : Type*) [Category C] [MonoidalCategory C] where
  X : C
  Y : C
  p : ExactPairing X Y
  q : ExactPairing Y X

namespace Mutual

def triple (P : Mutual C) : PairedTriple C := ⟨P.X,P.Y,P.X,P.p,P.q⟩

/-- Identify the bidual in the mutual pairings with the chosen double dual. -/
def comparison (P : Mutual C) : P.X ≅ (doubleDual C).obj P.X :=
  PairedTriple.mapIso P.triple (PairedTriple.chosen P.X) (Iso.refl _)

theorem comparison_eq (P : Mutual C) :
    P.comparison = PivotalTrace.pairBidual P.p P.q := by
  apply Iso.ext
  let hX := HasRightDual.exact (X := P.X)
  let hY := HasRightDual.exact (X := P.Xᘁ)
  let u := rightDualIso P.p hX
  let q' := @exactPairingCongrLeft C _ _ (P.Xᘁ) P.Y P.X P.q u.symm
  change mate hY P.q u.inv = mate hY q' (𝟙 _)
  apply (Slides.mate _ _ _).unique
  have H := Slides.mate hY q' (𝟙 _)
  simpa only [Slides, MonoidalCategory.whiskerLeft_id, Category.id_comp] using H

/-- A splitting vertex unchanged by the double bend intertwines the simple
bidual comparisons and the tensorator of the chosen double-dual functor. -/
theorem tensor_on_channel (T P Q : Mutual C) (f : T.X ⟶ P.X ⊗ Q.X)
    (hf : PairedTriple.map T.triple (P.triple.tensor Q.triple) f = f) :
    f ≫ (P.comparison.hom ⊗ Q.comparison.hom) ≫ (tensorComparison P.X Q.X).hom =
      T.comparison.hom ≫ (doubleDual C).map f := by
  let X := PairedTriple.chosen P.X
  let Y := PairedTriple.chosen Q.X
  let Z := PairedTriple.chosen (P.X ⊗ Q.X)
  change f ≫ (PairedTriple.map P.triple X (𝟙 _) ⊗ PairedTriple.map Q.triple Y (𝟙 _)) ≫
    PairedTriple.map (X.tensor Y) Z (𝟙 _) =
    PairedTriple.map T.triple (PairedTriple.chosen T.X) (𝟙 _) ≫
      PairedTriple.map (PairedTriple.chosen T.X) Z f
  rw [← PairedTriple.map_tensor, ← hf, ← PairedTriple.map_comp, ← PairedTriple.map_comp]
  rw [hf, ← PairedTriple.map_comp]
  simp only [Category.comp_id, Category.id_comp, tensor_id]
  exact congrArg (PairedTriple.map T.triple Z) (Category.comp_id f)

end Mutual
end TYSemigroups.Pivotal
