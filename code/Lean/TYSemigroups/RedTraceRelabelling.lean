import TYSemigroups.RedPowerTrace
import TYSemigroups.RedTowerRelabelling

/-! Reading the local closure on a fixed red-power representative after
retracting the ambient labels. -/
namespace TYSemigroups.Diagram.RedPowerTrace
open IdealRelabelling RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [h : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations (GroupIdeal.whole A) χ τ

theorem scalar_redRelabel (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) (f : EndWord D (Word.redPower n hn)) :
    scalar I χ ρ _ f = localScalar χ ρ (Word.redPower n hn) (redRelabel (retractIdeal I) χ n hn f) :=
  (localScalar_cast χ ρ (retract_power I hn) ((retractIdeal I).mapHom χ τ h.out _ _ f)).symm

end TYSemigroups.Diagram.RedPowerTrace
