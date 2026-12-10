import TYSemigroups.FixedTreeBasis

/-! Dimension of a simple-to-binary Hom in the presented calculus. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Fintype A] [Semigroup S] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ

/-- A tree pair from one simple strand to a pair of strands is exactly the
choice of the single binary vertex with that source label as output. -/
def strandPairEquiv (t x y : Option S) :
    FixedPairs I χ τ (.one t) ((Word.one x).append (.one y)) ≃
      PLift (t ∈ outputs I x y) where
  toFun p := by
    obtain ⟨r,p,q⟩ := p
    change FusionProjection I (.of t) r at p
    change FusionProjection I (.mul (.of x) (.of y)) r at q
    cases p
    cases q with
    | join l r o =>
      cases l
      cases r
      exact ⟨o.property⟩
  invFun h := ⟨t, .leaf t, .join (.leaf x) (.leaf y) ⟨t,h.down⟩⟩
  left_inv := by
    rintro ⟨r,p,q⟩
    change FusionProjection I (.of t) r at p
    change FusionProjection I (.mul (.of x) (.of y)) r at q
    cases p
    cases q with
    | join l r o =>
      cases l
      cases r
      rfl
  right_inv _ := Subsingleton.elim _ _

open scoped Classical in
/-- Formula (5D.4) specialized to the multiplicity-free binary fusion rule. -/
theorem finrank_strand_to_pair (hτ : (Fintype.card A : k) * τ^2 = 1) (t x y : Option S) :
    Module.finrank k (Hom D (.one t) ((Word.one x).append (.one y))) =
      if t ∈ outputs I x y then 1 else 0 := by
  classical
  let b := fixedTreeBasis I χ τ hτ (.one t) ((Word.one x).append (.one y))
  let e := strandPairEquiv I χ (τ := τ) t x y
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr e]
  by_cases h : t ∈ outputs I x y
  · letI : Unique (PLift (t ∈ outputs I x y)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [h]
  · letI : IsEmpty (PLift (t ∈ outputs I x y)) := ⟨fun p => h p.down⟩
    simp [h]

end TYSemigroups.Diagram
