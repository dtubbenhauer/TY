import TYSemigroups.StrandPairing
import TYSemigroups.BlackSnake

/-! Black duals. The all-black recoupling row identifies the two composites
of multiplication vertices. For an inverse pair, cancelling their inverses
on the outer ends of this square gives both snakes. -/

namespace TYSemigroups.Diagram.ErasedWord

open CategoryTheory CategoryTheory.MonoidalCategory

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "B" s => pos D (Word.one (some s))

variable [Fintype S] (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

/-- A black unit and its inverse form a dual pair. The cup splits the unit
into the ordered pair and the cap fuses the pair in reverse order. -/
noncomputable def positiveBlackUnitPairing (s : Sˣ) :
    letI := positiveMonoidal I χ hτ
    ExactPairing (B (s:S)) (B ((↑s⁻¹):S)) := by
  letI := positiveMonoidal I χ hτ
  let x := (s : S)
  let y := (↑s⁻¹ : S)
  have hxy : x*y = 1 := s.mul_inv
  have hyx : y*x = 1 := s.inv_mul
  let p := blackProductIso I χ (τ := τ) x y 1 hxy
  let q := blackProductIso I χ (τ := τ) y x 1 hyx
  refine ⟨p.inv, q.hom, ?_, ?_⟩
  · let P := diagramTensorIso D q (Iso.refl (B y))
    let Q := diagramTensorIso D (Iso.refl (B y)) p
    let L := leftVertex D (some y)
    let R := rightVertex D (some y)
    have a : (α_ (B y) (B x) (B y)).inv = 𝟙 _ := rfl
    have b : (B y) ◁ p.inv = Q.inv := rfl
    have c : q.hom ▷ (B y) = P.hom := rfl
    have d : (ρ_ (B y)).hom = R.hom := by
      change (rightContract D _).hom = _
      simp [rightContract, Word.one, R]
    have e : (λ_ (B y)).inv = L.inv := rfl
    rw [a,b,c,d,e]
    rw [Category.id_comp]
    exact blackSnake_reverse I χ x y 1 hxy hyx (one_mul y) (mul_one y)
  · let P := diagramTensorIso D p (Iso.refl (B x))
    let Q := diagramTensorIso D (Iso.refl (B x)) q
    let L := leftVertex D (some x)
    let R := rightVertex D (some x)
    have a : (α_ (B x) (B y) (B x)).hom = 𝟙 _ := rfl
    have b : p.inv ▷ (B x) = P.inv := rfl
    have c : (B x) ◁ q.hom = Q.hom := rfl
    have d : (λ_ (B x)).hom = L.hom := rfl
    have e : (ρ_ (B x)).inv = R.inv := by
      change (rightContract D _).inv = _
      simp [rightContract, Word.one, R]
    rw [a,b,c,d,e]
    rw [Category.id_comp]
    exact blackSnake I χ x y 1 hxy hyx (one_mul x) (mul_one x)

/-- The same fusion/splitting dual pair in the monoidal category with actual
empty boundary. The inverse of the global unit is also represented by that
empty boundary. -/
noncomputable def blackUnitPairing (s : Sˣ) :
    letI := monoidal I χ hτ
    ExactPairing (strandObject I χ (τ := τ) (some (s:S))) (strandObject I χ (τ := τ) (some (↑s⁻¹:S))) :=
  singleStrandPairing I χ hτ _ _ (positiveBlackUnitPairing I χ hτ s)

end TYSemigroups.Diagram.ErasedWord
