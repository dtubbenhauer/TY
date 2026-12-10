import TYSemigroups.ThreeStrandPivotalClosure
import TYSemigroups.EmbeddedLocalVertices

/-! The three-red closure along a group ideal inside a possibly nonunital
semigroup. All boundary labels are local, so full faithfulness gives a unique
local diagram for every such ambient coupon. -/
open CategoryTheory
namespace TYSemigroups.Diagram.IdealRelabelling

open ThreeRedTrees
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "F" => includeIdeal I
local notation "G" => IdealRelabelling.functor (includeIdeal I) χ τ hn.out
local notation "w₀" => ErasedWord.pos D₀ triple
local notation "e₀" => ErasedWord.pos D₀ (Word.one (some (1 : A)))
local notation "e" => Word.one (some I.localUnit)

private theorem fix_id (U : Word A) :
    (F).mapHom χ τ hn.out _ _ (ofRaw D₀ (.id U)) = ofRaw D (.id ((F).word U)) :=
  (G).map_id ⟨U⟩
private theorem preservesComp {U V W : Word A} (f : Hom D₀ U V) (g : Hom D₀ V W) :
    (F).mapHom χ τ hn.out _ _ (compQ D₀ f g) =
      compQ D ((F).mapHom χ τ hn.out _ _ f) ((F).mapHom χ τ hn.out _ _ g) :=
  (G).map_comp (X := ⟨U⟩) (Y := ⟨V⟩) (Z := ⟨W⟩) f g

private abbrev rr (K : GroupIdeal A S) (a : A) : outputs K none none :=
  ⟨some (K.incl a), by classical simp [outputs, FusionRules.simple]⟩
private abbrev br (K : GroupIdeal A S) (a : A) : outputs K (some (K.incl a)) none :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

private theorem include_PL (a : A) :
    (F).mapHom χ τ hn.out _ _ (PL D₀ a) = PL D a := by
  let p := ofRaw D₀ (.proj _ _ (rr J a))
  let q := ofRaw D₀ (.proj _ _ (br J a))
  let r := ofRaw D₀ (.id (red (S := A)))
  have pl : PL D₀ a = compQ D₀ (tensorQ D₀ p r) q := by
    simp only [PL, leftFusion, p, q, r, tensorQ_ofRaw, compQ_ofRaw]
  have pl' : PL D a = compQ D (tensorQ D (ofRaw D (.proj _ _ (rr I a))) (ofRaw D (.id red)))
      (ofRaw D (.proj _ _ (br I a))) := by
    simp only [PL, leftFusion, tensorQ_ofRaw, compQ_ofRaw]
  rw [pl, pl']
  refine (preservesComp I χ (tensorQ D₀ p r) q).trans ?_
  apply congrArg₂ (fun f g => compQ D (U := triple) (V := (Word.one (some (I.incl a))).append red) (W := red) f g)
  · have h := (F).map_tensor χ τ hn.out p r
    dsimp only [p,r] at h
    erw [(F).map_project χ τ hn.out none none (rr J a), fix_id I χ red] at h
    exact h
  · exact (F).map_project χ τ hn.out _ _ (br J a)

private theorem include_IL (a : A) :
    (F).mapHom χ τ hn.out _ _ (IL D₀ a) = IL D a := by
  let i := ofRaw D₀ (.incl _ _ (rr J a))
  let u := ofRaw D₀ (.incl _ _ (br J a))
  let r := ofRaw D₀ (.id (red (S := A)))
  have il : IL D₀ a = compQ D₀ u (tensorQ D₀ i r) := rfl
  have il' : IL D a = compQ D (ofRaw D (.incl _ _ (br I a)))
      (tensorQ D (ofRaw D (.incl _ _ (rr I a))) (ofRaw D (.id red))) := rfl
  rw [il, il']
  refine (preservesComp I χ u (tensorQ D₀ i r)).trans ?_
  apply congrArg₂ (fun f g => compQ D (U := red) (V := (Word.one (some (I.incl a))).append red) (W := triple) f g)
  · exact (F).map_include χ τ hn.out _ _ (br J a)
  · have h := (F).map_tensor χ τ hn.out i r
    dsimp only [i,r] at h
    erw [(F).map_include χ τ hn.out none none (rr J a), fix_id I χ red] at h
    exact h

/-- The fully faithful inclusion sends the local tree matrix unit to the
original ambient diagram with target channel a and source channel c. -/
theorem includeIdeal_map_matrixUnit (a c : A) :
    (G).map (X := w₀) (Y := w₀) (matrixUnit J χ a c) = matrixUnit I χ a c := by
  change (F).mapHom χ τ hn.out _ _ (compQ D₀ (PL D₀ c) (IL D₀ a)) = _
  rw [preservesComp, include_PL, include_IL]
  rfl

/-- Close a three-red ambient diagram locally, then include the resulting
diagram at the surviving black ideal identity. -/
noncomputable def closeTripleAtIdeal (ρ : k) (f : Hom D triple triple) : Hom D e e :=
  (G).map (X := e₀) (Y := e₀)
    (PivotalClosure.closeTriple χ ρ ((G).preimage (X := w₀) (Y := w₀) f))

open scoped Classical in
/-- Lemma 7F.1 in the endomorphisms of the ideal unit inside the ambient
diagram calculus, including for nonunital S. -/
theorem closeTripleAtIdeal_matrixUnit (ρ : k) (hρ : ρ^2 = 1) (a c : A) :
    closeTripleAtIdeal I χ ρ (matrixUnit I χ a c) =
      if a = c then (ρ * τ⁻¹) • ofRaw D (.id e) else 0 := by
  rw [← includeIdeal_map_matrixUnit I χ a c, closeTripleAtIdeal, Functor.preimage_map,
    PivotalClosure.closeTriple_matrixUnit χ ρ hρ]
  by_cases h : a = c
  · rw [if_pos h, if_pos h]
    change (F).mapHom χ τ hn.out _ _ (_ • _) = _
    rw [map_smul, fix_id]
    rfl
  · rw [if_neg h, if_neg h]
    exact Functor.map_zero _ _ _

end TYSemigroups.Diagram.IdealRelabelling
