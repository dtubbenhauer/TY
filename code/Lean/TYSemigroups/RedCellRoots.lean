import TYSemigroups.RedPathCoordinates
import TYSemigroups.FixedTreeBasis

/-! The root poset and the indexing sets in Proposition 6D.1. A root
belongs to the poset precisely when a fixed splitting tree has that root. -/

namespace TYSemigroups.Diagram.RedCells

open RedPath
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S]
    [Field k] {I : GroupIdeal A S} (D : Relations I k)

/-- The occurring ambient roots, with their antichain order. -/
def Root (W : Word S) := {t : Option S // Nonempty ((fixedComb D).Index W t)}

instance (W : Word S) : PartialOrder (Root D W) where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp] theorem root_le_iff {W : Word S} (s t : Root D W) : s ≤ t ↔ s = t := Iff.rfl

noncomputable instance (W : Word S) : Fintype (Root D W) := by
  classical
  unfold Root
  infer_instance

/-- Each tree pair gives an occurring root and two independent path indices. -/
def pairIndexEquiv (W : Word S) :
    (Σ t : Root D W, (fixedComb D).Index W t.1 × (fixedComb D).Index W t.1) ≃
      TreeBasis.Pair ((fixedComb D).Index W) ((fixedComb D).Index W) where
  toFun p := ⟨p.1.1, p.2.2, p.2.1⟩
  invFun p := ⟨⟨p.1, ⟨p.2.1⟩⟩, p.2.2, p.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (I) (χ : TYBicharacter A k) (τ : k) (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "𝒟" => globalRelations I χ τ

/-- The basis indexed first by an occurring root, then by the upper and lower trees. -/
noncomputable def cellBasis (W : Word S) :
    Basis (Σ t : Root 𝒟 W, (fixedComb 𝒟).Index W t.1 × (fixedComb 𝒟).Index W t.1) k
      (CategoryTheory.End (Object.mk (R := 𝒟) W)) :=
  (fixedTreeBasis I χ τ hτ W W).reindex (pairIndexEquiv 𝒟 W).symm

@[simp] theorem cellBasis_apply (W : Word S) (t : Root 𝒟 W) (μ ℓ : (fixedComb 𝒟).Index W t.1) :
    cellBasis I χ τ hτ W ⟨t, μ, ℓ⟩ = fixedPairMap I χ τ W W ⟨t.1, ℓ, μ⟩ :=
  (Basis.reindex_apply (fixedTreeBasis I χ τ hτ W W) (pairIndexEquiv 𝒟 W).symm ⟨t,μ,ℓ⟩).trans
    (fixedTreeBasis_apply I χ τ hτ W W ⟨t.1,ℓ,μ⟩)

variable {I}

/-- The sole root of an odd power, including the single red strand. -/
def redRoot (r : ℕ) : Root D (oddWord r) :=
  ⟨none, ⟨oddIndexEquiv D r (fun _ => 1)⟩⟩

theorem odd_root_eq (r : ℕ) (t : Root D (oddWord r)) : t = redRoot D r := by
  apply Subtype.ext
  change t.1 = none
  by_contra h
  exact (t.2.elim fun p => (odd_other_empty D r t.1 h).false p)

/-- The root of an even block is precisely the image of the stated ideal label. -/
def blackRoot (r : ℕ) (t : A) : Root D (evenWord r) :=
  ⟨some (I.incl t), ⟨evenIndexEquiv D r t (fun _ => 1)⟩⟩

noncomputable def evenRootsEquiv (r : ℕ) : A ≃ Root D (evenWord r) :=
  Equiv.ofBijective (blackRoot D r) ⟨fun _ _ h => I.incl_injective
    (Option.some.inj (congrArg Subtype.val h)), fun p => by
      classical
      have hp : ∃ t, some (I.incl t) = p.1 := by
        by_contra hn
        exact p.2.elim fun q => (even_other_empty D r p.1 hn).false q
      obtain ⟨t,ht⟩ := hp
      exact ⟨t,Subtype.ext ht⟩⟩

@[simp] theorem evenRootsEquiv_apply (r : ℕ) (t : A) :
    evenRootsEquiv D r t = blackRoot D r t := rfl

@[simp] theorem card_odd_roots (r : ℕ) : Fintype.card (Root D (oddWord r)) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨redRoot D r, odd_root_eq D r⟩

@[simp] theorem card_even_roots (r : ℕ) : Fintype.card (Root D (evenWord r)) = Fintype.card A :=
  Fintype.card_congr (evenRootsEquiv D r).symm

end TYSemigroups.Diagram.RedCells
