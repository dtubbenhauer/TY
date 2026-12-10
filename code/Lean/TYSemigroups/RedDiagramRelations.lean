import TYSemigroups.ClockPresentation
import TYSemigroups.RedAdjacent
import TYSemigroups.RedDisjoint

/-! The named generators of the abstract presentation evaluated as diagrams. -/

namespace TYSemigroups.Diagram.RedSites
open ClockPresentation

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
include hτ

/-- Relations (6C.2)–(6C.4) for the actual Fourier diagrams on `d+2` strands. -/
theorem diagram_laws (d : ℕ) : Laws χ (u D χ d) where
  one := u_one D χ d
  mul := u_mul D χ d
  adjacent := u_adjacent I χ hτ d
  distant i j h x y := (u_disjoint D χ d i j h x y).eq

/-- The canonical homomorphism from the quotient of the free algebra to diagrams. -/
noncomputable def diagramMap (d : ℕ) : Presented χ (d+1) →ₐ[k] B D d :=
  lift (diagram_laws I χ hτ d)

@[simp] theorem diagramMap_generator (d : ℕ) (i : Fin (d+1)) (x : A) :
    diagramMap I χ hτ d (generator χ i x) = u D χ d i x :=
  lift_generator _ _ _

end TYSemigroups.Diagram.RedSites
