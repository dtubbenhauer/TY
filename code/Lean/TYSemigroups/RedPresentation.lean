import TYSemigroups.RedDiagramRelations
import TYSemigroups.RedDiagramGeneration

/-! Theorem 6C.1. The abstract generators and ordered words in the presentation
evaluate to the specified diagrams on every red power of length at least two. -/

namespace TYSemigroups.Diagram.RedSites
open ClockPresentation

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
include hτ

private theorem dimension (d : ℕ) : Module.finrank k (B D d) = Fintype.card A ^ (d+1) :=
  RedBlocks.finrank_end_redPower I χ τ hτ (d+2) (by omega)

/-- Theorem 6C.1 on `n = d+2` strands, with the quotient by precisely (6C.2)–(6C.4). -/
noncomputable def presentationEquiv (d : ℕ) : Presented χ (d+1) ≃ₐ[k] B D d :=
  operatorEquiv (diagram_laws I χ hτ d) (diagram_generates I χ hτ d) (dimension I χ hτ d)

/-- The isomorphism takes each named generator to its placed Fourier diagram. -/
@[simp] theorem presentationEquiv_generator (d : ℕ) (i : Fin (d+1)) (x : A) :
    presentationEquiv I χ hτ d (generator χ i x) = u D χ d i x :=
  operatorEquiv_generator _ _ _ _ _

/-- (6C.5). An algebra basis indexed by one label from the group ideal per site. -/
noncomputable def orderedBasis (d : ℕ) : Basis (Fin (d+1) → A) k (B D d) :=
  operatorBasis (diagram_laws I χ hτ d) (diagram_generates I χ hτ d) (dimension I χ hτ d)

@[simp] theorem orderedBasis_apply (d : ℕ) (labels : Fin (d+1) → A) :
    orderedBasis I χ hτ d labels = (List.ofFn (fun i => u D χ d i (labels i))).prod :=
  operatorBasis_apply _ _ _ _

end TYSemigroups.Diagram.RedSites
