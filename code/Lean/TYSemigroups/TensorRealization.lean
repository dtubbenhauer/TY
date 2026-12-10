import TYSemigroups.TensorNaturality

/-! The tensorator sends the product of any two child columns to their
actual juxtaposition after inserting the chosen splitting vertex. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

/-- A vector in the ordinary block coordinates is represented by a linear
combination of inclusions of the simple root into the word. -/
noncomputable def splitVector (U : Word S) (x : Option S) :
    ((fixedComb D).Index U x → k) →ₗ[k] Hom D (.one x) U :=
  (realizeBlock I χ hτ U x).comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap

theorem splitVector_basis (U : Word S) (x : Option S) (i : (fixedComb D).Index U x) :
    splitVector I χ hτ U x (Pi.basisFun k _ i) = (fixedComb D).J i := by
  classical
  change realizeBlock I χ hτ U x ((Finsupp.linearEquivFunOnFinite k k _).symm _) = _
  rw [Pi.basisFun_apply, Finsupp.linearEquivFunOnFinite_symm_single, realizeBlock_single]

/-- Bilinear form of the tensor comparison: the two child coordinates can
be arbitrary vectors in their multiplicity spaces. -/
theorem realize_tensorComparison_vector (U V : Word S) {x y t : Option S}
    (z : t ∈ outputs I x y) (a : (fixedComb D).Index U x → k) (b : (fixedComb D).Index V y → k) :
    realizeBlock I χ hτ (U.append V) t
      (tensorComparison I χ hτ U V t (fusionVector (X := (fixedComb D).Index U) (Y := (fixedComb D).Index V) I z a b)) =
    compQ D (ofRaw D (Raw.incl x y ⟨t,z⟩))
      (tensorQ D (splitVector I χ hτ U x a) (splitVector I χ hτ V y b)) := by
  classical
  nth_rw 1 [← (Pi.basisFun k _).sum_repr a]
  nth_rw 1 [← (Pi.basisFun k _).sum_repr b]
  conv_rhs => rw [← (Pi.basisFun k _).sum_repr a, ← (Pi.basisFun k _).sum_repr b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, splitVector_basis, fusionVector_basis]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (_ • ·) (realize_tensorComparison I χ hτ U V t ⟨x,y,i,j,z⟩)

end TYSemigroups.Diagram
