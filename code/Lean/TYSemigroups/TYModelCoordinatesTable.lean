import TYSemigroups.CategoricalTYExistence
import TYSemigroups.TYModelCoordinates
import TYSemigroups.TYTableRelabelling

/-! Recognition of the classifying parameters from the canonical vertices of
the reduced diagram category. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace TYSemigroups.TYChannels.DiagramModel
open Diagram Diagram.ErasedWord Diagram.DualChannels VertexGauge VertexGauge.RawCoefficients
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "V" => Mat_ (ErasedWord.Object D)
local notation "B" => simpleSum J χ (τ := τ)
local instance tableCoordinateMonoidal : MonoidalCategory V := additiveMonoidalCategory J χ hn.out

/-- Finite biproduct contraction with a label type in any universe. -/
private theorem lift_desc_finite {C : Type*} [Category C] [Preadditive C]
    {ι : Type*} [Fintype ι] {S : ι → C} [HasBiproduct S] {X Y : C}
    (g : ∀ i, X ⟶ S i) (h : ∀ i, S i ⟶ Y) :
    biproduct.lift g ≫ biproduct.desc h = ∑ i, g i ≫ h i := by
  classical
  have eq : biproduct.desc h = ∑ i, biproduct.π S i ≫ h i := by
    apply biproduct.hom_ext'
    intro i
    simp [Preadditive.comp_sum, biproduct.ι_π_assoc, dite_comp]
  rw [eq, Preadditive.comp_sum]
  simp only [biproduct.lift_π_assoc]

/-- The red-square isomorphism indexed directly by group labels. -/
def modelSquare : B none ⊗ B none ≅ ⨁ fun a : A => B (some a) where
  hom := biproduct.lift fun a : A => simpleFusionP J χ none none (ThreeRedTrees.redChannels a)
  inv := biproduct.desc fun a : A => simpleFusionI J χ none none (ThreeRedTrees.redChannels a)
  hom_inv_id := by
    rw [lift_desc_finite (S:=fun a : A => B (some a))
      (g:=fun a : A => simpleFusionP J χ none none (ThreeRedTrees.redChannels a))
      (h:=fun a : A => simpleFusionI J χ none none (ThreeRedTrees.redChannels a))]
    have h := simpleFusion_complete J χ (τ:=τ) none none
    rw [← (ThreeRedTrees.redChannels (I:=J)).sum_comp] at h
    exact h
  inv_hom_id := by
    classical
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [biproduct.ι_desc_assoc,Category.id_comp,Category.assoc,biproduct.lift_π]
    by_cases h : i=j
    · subst j
      rw [biproduct.ι_π_self]
      exact simpleFusion_cancel J χ none none _
    · rw [biproduct.ι_π_ne _ h]
      exact simpleSum_other_zero χ hn.out (fun ij => h (Option.some.inj ij)) _

/-- Reindexing the finite-index red square used by the realization gives
exactly the direct group-indexed square above. -/
theorem modelSquare_eq : modelSquare χ (τ:=τ) = redSquare χ := by
  classical
  let e := (Fintype.equivFin A).symm
  let w := biproduct.whiskerEquiv (g:=fun a : A => B (some a)) e (fun _ => Iso.refl _)
  apply Iso.ext
  apply (cancel_mono w.inv).mp
  change (modelSquare χ).hom ≫ w.inv = (_ ≫ w.hom) ≫ w.inv
  rw [Category.assoc,w.hom_inv_id,Category.comp_id]
  apply biproduct.hom_ext
  intro j
  dsimp only [w]
  rw [Category.assoc,biproduct.whiskerEquiv_inv_eq_lift,biproduct.lift_π]
  simp only [Iso.refl_hom,Category.comp_id]
  let f (a : A) : B none ⊗ B none ⟶ B (some a) := simpleFusionP J χ none none (ThreeRedTrees.redChannels a)
  change biproduct.lift f ≫ biproduct.π (fun a : A => B (some a)) (e j) =
    biproduct.lift (fun i => f (e i)) ≫ biproduct.π (fun i => B (some (e i))) j
  simp only [biproduct.lift_π]

private theorem out_iff {x y t : Option A} : out x y t ↔ admissible x y t := by
  cases x <;> cases y <;> cases t <;>
    simp [out,outputs,FusionRules.simple,admissible,GroupIdeal.whole,eq_comm]

local notation "p" => proj B (blackBlack χ) (blackRed χ) (redBlack χ) (modelSquare χ)
local notation "i" => incl B (blackBlack χ) (blackRed χ) (redBlack χ) (modelSquare χ)

private theorem proj_at {x y t : Option A} (h : out x y t) :
    p x y t = simpleFusionP J χ x y ⟨t,h⟩ := by
  have w := out_iff.mp h
  cases x with
  | some a =>
    cases y with
    | some b => change some (a*b)=t at w; subst t; rw [proj,singleProj_self]; rfl
    | none => change t=none at w; subst t; rw [proj,singleProj_self]; rfl
  | none =>
    cases y with
    | some b => change t=none at w; subst t; rw [proj,singleProj_self]; rfl
    | none => cases t with
      | none => exact False.elim (by cases w)
      | some a => exact biproduct.lift_π _ _

private theorem incl_at {x y t : Option A} (h : out x y t) :
    i x y t = simpleFusionI J χ x y ⟨t,h⟩ := by
  have w := out_iff.mp h
  cases x with
  | some a =>
    cases y with
    | some b => change some (a*b)=t at w; subst t; rw [incl,singleIncl_self]; rfl
    | none => change t=none at w; subst t; rw [incl,singleIncl_self]; rfl
  | none =>
    cases y with
    | some b => change t=none at w; subst t; rw [incl,singleIncl_self]; rfl
    | none => cases t with
      | none => exact False.elim (by cases w)
      | some a => exact biproduct.ι_desc _ _

local instance tableCoordinateKernels : HasKernels V := modelHasKernels χ (τ:=τ)
local instance tableCoordinateSimple (t : Option A) : Simple (B t) := strand_simple χ t
local instance tableCoordinateFinitehom (t : Option A) : FiniteDimensional k (B t ⟶ B t) := finiteHom χ _ _
local instance tableCoordinateTensoradditive : MonoidalPreadditive V := additiveMonoidalPreadditive J χ hn.out

theorem raw_model [IsAlgClosed k] :
    raw B (blackBlack χ) (blackRed χ) (redBlack χ) (modelSquare χ) (strand_labels χ)
      = normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ) := by
  apply ext_entries
  intro x y z t l r
  by_cases h : Permitted x y z t l r
  · obtain ⟨hl,ht,hr,hs⟩ := h
    let h₁ := out_iff.mpr hl
    let h₂ := out_iff.mpr ht
    let h₃ := out_iff.mpr hr
    let h₄ := out_iff.mpr hs
    rw [raw_entry]
    apply smul_left_injective k (id_nonzero (B t))
    dsimp only
    rw [ChannelAssociator.entry_eq (k:=k) B p i x y z t l r]
    simp only [ChannelAssociator.splittingLeft,ChannelAssociator.fusionRight,
      incl_at χ h₁,incl_at χ h₂,proj_at χ h₃,proj_at χ h₄,Category.assoc]
    simpa only [overlap,MonoidalCategory.tensorHom_id,id_tensorHom] using diagram_overlap χ h₁ h₂ h₃ h₄
  · unfold Permitted at h
    simp only [entry, if_neg h]
/-- The canonical realization in the classification has precisely its supplied
parameters in its own fusion vertices. -/
theorem raw_diagram [IsAlgClosed k] :
    let M := Realization.diagram χ τ hn.out
    raw M.strand M.blackBlack M.blackRed M.redBlack M.redSquare M.labels =
      normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ) := by
  have h := raw_model χ (τ:=τ)
  rw [modelSquare_eq χ] at h
  exact h

end
end TYSemigroups.TYChannels.DiagramModel
