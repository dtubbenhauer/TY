import TYSemigroups.PositiveSemigroupal

/-! # One-channel fusion and absorption

For the three binary vertices with a black input, completeness has just
one summand. Hence the generating splitting is inverse to the generating
projection. The ambient semigroup need not have an identity.
-/

open CategoryTheory
namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

local notation "obj" => Object.mk (R := R)

/-- The isomorphism at a multiplicity-one vertex with a unique output. -/
noncomputable def uniqueOutputIso (x y t : Option S)
    (h : ∀ z, z ∈ outputs I x y ↔ z = t) :
    obj ((Word.one x).append (.one y)) ≅ obj (.one t) := by
  classical
  let v : outputs I x y := ⟨t, (h t).mpr rfl⟩
  refine ⟨ofRaw R (.proj x y v), ofRaw R (.incl x y v), ?_, vertex_cancel R x y v⟩
  have hv : ∀ b : outputs I x y, b = v := fun b => Subtype.ext ((h b).mp b.property)
  have H := vertex_complete R x y
  rwa [Finset.sum_eq_single v (fun b _ hb => (hb (hv b)).elim) (by simp)] at H

/-- Multiply two black strands, preserving their order in the semigroup. -/
noncomputable def blackBlackIso (s t : S) :
    obj ((Word.one (some s)).append (.one (some t))) ≅ obj (.one (some (s * t))) :=
  uniqueOutputIso R _ _ _ (by simp [outputs, FusionRules.simple])

/-- Absorb a black strand into the red strand immediately to its right. -/
noncomputable def blackRedIso (s : S) :
    obj ((Word.one (some s)).append (.one none)) ≅ obj (.one none) :=
  uniqueOutputIso R _ _ _ (by simp [outputs, FusionRules.simple])

/-- Absorb a terminal black strand into the red strand immediately to its left. -/
noncomputable def redBlackIso (s : S) :
    obj ((Word.one none).append (.one (some s))) ≅ obj (.one none) :=
  uniqueOutputIso R _ _ _ (by simp [outputs, FusionRules.simple])

/-- Juxtaposition of isomorphisms on two nonempty words. -/
noncomputable def diagramTensorIso {U V X Y : Word S} (f : obj U ≅ obj V) (g : obj X ≅ obj Y) :
    obj (U.append X) ≅ obj (V.append Y) where
  hom := tensorQ R f.hom g.hom
  inv := tensorQ R f.inv g.inv
  hom_inv_id := by
    change (wordSemigroupal R).tensorMap f.hom g.hom ≫ (wordSemigroupal R).tensorMap f.inv g.inv = _
    rw [← (wordSemigroupal R).tensor_comp, f.hom_inv_id, g.hom_inv_id]
    exact (wordSemigroupal R).tensor_id _ _
  inv_hom_id := by
    change (wordSemigroupal R).tensorMap f.inv g.inv ≫ (wordSemigroupal R).tensorMap f.hom g.hom = _
    rw [← (wordSemigroupal R).tensor_comp, f.inv_hom_id, g.inv_hom_id]
    exact (wordSemigroupal R).tensor_id _ _

end TYSemigroups.Diagram
