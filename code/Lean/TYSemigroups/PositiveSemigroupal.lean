import TYSemigroups.Semigroupal
import TYSemigroups.AdditiveAssociatorNaturality

/-! Semigroupal structures on positive diagram words.
These constructions require no unit in the ambient semigroup. -/
open CategoryTheory
namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

def wordTensor (U V : Object R) : Object R := ⟨U.word.append V.word⟩

private theorem tensor_id_diag (X Y : Object R) :
    tensorQ R (𝟙 X) (𝟙 Y) = (𝟙 (wordTensor R X Y)) := by
  change tensorQ R (ofRaw R (Raw.id _)) (ofRaw R (Raw.id _)) = ofRaw R (Raw.id _)
  rw [tensorQ_ofRaw]
  exact law_eq R (.tensor_id _ _)

private theorem tensor_cast_obj {U V X Y : Object R} (a : U = V) (b : X = Y) :
    tensorQ R (eqToHom a) (eqToHom b) = eqToHom (congrArg₂ (wordTensor R) a b) := by
  subst V Y
  exact tensor_id_diag R _ _

noncomputable def wordSemigroupal : Semigroupal (Object R) where
  tensor := wordTensor R
  tensorMap f g := tensorQ R f g
  tensor_id := tensor_id_diag R
  tensor_comp a b c d := tensorQ_interchange (R := R) a c b d
  assocIso X Y Z := eqToIso (wordAssocObj R X Y Z)
  assoc_natural f g h := (wordAssoc_natural R f g h).symm
  pentagon W X Y Z := by
    change tensorQ R (eqToHom (wordAssocObj R W X Y)) (𝟙 Z) ≫
      eqToHom (wordAssocObj R W (wordTensor R X Y) Z) ≫ tensorQ R (𝟙 W) (eqToHom (wordAssocObj R X Y Z)) =
      eqToHom (wordAssocObj R (wordTensor R W X) Y Z) ≫ eqToHom (wordAssocObj R W X (wordTensor R Y Z))
    have first : tensorQ R (eqToHom (wordAssocObj R W X Y)) (𝟙 Z) = _ :=
      tensor_cast_obj R (wordAssocObj R W X Y) (rfl : Z = Z)
    have last : tensorQ R (𝟙 W) (eqToHom (wordAssocObj R X Y Z)) = _ :=
      tensor_cast_obj R (rfl : W = W) (wordAssocObj R X Y Z)
    refine (congrArg₂ (fun f g => f ≫ eqToHom (wordAssocObj R W (wordTensor R X Y) Z) ≫ g) first last).trans ?_
    simp

end TYSemigroups.Diagram
