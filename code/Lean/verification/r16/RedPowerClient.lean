import TYSemigroups.AdjoinedUnitRedPowers
import TYSemigroups.AdjoinedUnitSupport

/-! A separate client application of the two support conclusions added after the
first client run. Run this file under the path-dependent client's Lake environment. -/
open CategoryTheory CategoryTheory.Limits
namespace RedPowerClient
open TYSemigroups Diagram
open scoped AdjoinedUnit
universe u v
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]
  (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k)*τ^2 = 1)
local notation "D" => globalRelations (AdjoinedUnit.ideal A) χ τ
local notation "D₀" => globalRelations (GroupIdeal.whole A) χ τ

/-- On the equivalence to Vec × the old category, the same object has zero
first component and the original n-fold red word for its second component. -/
theorem bothComponents (n : ℕ) (hn : 0 < n) :
    let E := AdjoinedUnit.vecPlusTY χ H
    let X := E.functor.obj ((Mat_.embedding (ErasedWord.Object D)).obj
      ⟨ErasedWord.redPower (WithOne A) n⟩)
    IsZero X.1 ∧ Nonempty (X.2 ≅ (Mat_.embedding (ErasedWord.Object D₀)).obj
      ⟨ErasedWord.redPower A n⟩) :=
  ⟨AdjoinedUnit.vecPlusTY_redPower_isZero χ H n hn, ⟨AdjoinedUnit.vecPlusTY_redPower_oldIso χ H n hn⟩⟩

#print axioms bothComponents
end RedPowerClient
