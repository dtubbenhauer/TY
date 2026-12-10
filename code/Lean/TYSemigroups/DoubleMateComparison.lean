import TYSemigroups.DualPairMates
import TYSemigroups.PivotalDoubleFunctor

/-! Coherence of double mates. Keeping track of the three objects lets us
compare two choices of nested pairings over the same boundary. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Two consecutive chosen exact pairings. -/
structure PairedTriple (C : Type*) [Category C] [MonoidalCategory C] where
  base : C
  dual : C
  bidual : C
  first : ExactPairing base dual
  second : ExactPairing dual bidual

namespace PairedTriple

variable (P Q R : PairedTriple C)

/-- Nested caps in the two successive orders. -/
def tensor (P Q : PairedTriple C) : PairedTriple C where
  base := P.base ⊗ Q.base
  dual := Q.dual ⊗ P.dual
  bidual := P.bidual ⊗ Q.bidual
  first := nested P.first Q.first
  second := nested Q.second P.second

def unit (C : Type*) [Category C] [MonoidalCategory C] : PairedTriple C :=
  ⟨𝟙_ C, 𝟙_ C, 𝟙_ C, unitPair C, unitPair C⟩

def chosen [RightRigidCategory C] (X : C) : PairedTriple C where
  base := X
  dual := Xᘁ
  bidual := (Xᘁ)ᘁ
  first := inferInstance
  second := inferInstance

/-- There is a unique twice-bent map over a specified map of base objects. -/
def map (f : P.base ⟶ Q.base) : P.bidual ⟶ Q.bidual :=
  mate Q.second P.second (mate P.first Q.first f)

theorem map_eq {f : P.base ⟶ Q.base} {g : Q.dual ⟶ P.dual} {h : P.bidual ⟶ Q.bidual}
    (a : Slides P.first Q.first f g) (b : Slides Q.second P.second g h) : map P Q f = h := by
  unfold map
  rw [(Slides.mate P.first Q.first f).unique a]
  exact (Slides.mate _ _ _).unique b

theorem map_id : map P P (𝟙 P.base) = 𝟙 P.bidual :=
  map_eq _ _ (Slides.id _) (Slides.id _)

theorem map_comp (f : P.base ⟶ Q.base) (g : Q.base ⟶ R.base) :
    map P R (f ≫ g) = map P Q f ≫ map Q R g :=
  map_eq _ _ ((Slides.mate _ _ f).comp (Slides.mate _ _ g))
    ((Slides.mate R.second Q.second _).comp (Slides.mate Q.second P.second _))

theorem map_tensor (W : PairedTriple C) (f : P.base ⟶ R.base) (g : Q.base ⟶ W.base) :
    map (P.tensor Q) (R.tensor W) (f ⊗ g) = map P R f ⊗ map Q W g :=
  map_eq _ _ ((Slides.mate _ _ f).tensor (Slides.mate _ _ g))
    ((Slides.mate W.second Q.second _).tensor (Slides.mate R.second P.second _))

theorem map_whiskerR (f : P.base ⟶ Q.base) :
    map (P.tensor R) (Q.tensor R) (f ▷ R.base) = map P Q f ▷ R.bidual := by
  simpa only [tensorHom_id, map_id] using map_tensor P R Q R f (𝟙 R.base)

theorem map_whiskerL (f : Q.base ⟶ R.base) :
    map (P.tensor Q) (P.tensor R) (P.base ◁ f) = P.bidual ◁ map Q R f := by
  simpa only [id_tensorHom, map_id] using map_tensor P Q P R (𝟙 P.base) f

theorem map_associator :
    map ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) (α_ _ _ _).hom =
      (α_ P.bidual Q.bidual R.bidual).hom :=
  map_eq _ _ (Slides.assoc P.first Q.first R.first) (Slides.assoc R.second Q.second P.second)

theorem map_leftUnitor :
    map ((unit C).tensor P) P (λ_ P.base).hom = (λ_ P.bidual).hom :=
  map_eq _ _ (Slides.leftUnitor P.first) (Slides.rightUnitorInv P.second)

theorem map_rightUnitor :
    map (P.tensor (unit C)) P (ρ_ P.base).hom = (ρ_ P.bidual).hom :=
  map_eq _ _ (Slides.rightUnitor P.first) (Slides.leftUnitorInv P.second)

def mapIso (i : P.base ≅ Q.base) : P.bidual ≅ Q.bidual where
  hom := map P Q i.hom
  inv := map Q P i.inv
  hom_inv_id := by rw [← map_comp, i.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, i.inv_hom_id, map_id]

end PairedTriple
end TYSemigroups.Pivotal
