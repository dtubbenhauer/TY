import TYSemigroups.RedSquareAssociator
import TYSemigroups.PentagonComponents

/-! # Zero-padded binary TY channel maps

A fusion isomorphism with a unique output contributes a single channel. For
the red square use its chosen isomorphism to the biproduct of the black
simples. All other outputs have zero maps in both directions.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open VertexGauge.RawCoefficients
noncomputable section
variable {J C : Type*} [Category C] [Preadditive C] (Y : J → C)
open scoped Classical in
def singleProj {V : C} {j : J} (f : V ≅ Y j) (t : J) : V ⟶ Y t :=
  if h : j=t then (f ≪≫ eqToIso (congrArg Y h)).hom else 0

open scoped Classical in
def singleIncl {V : C} {j : J} (f : V ≅ Y j) (t : J) : Y t ⟶ V :=
  if h : j=t then (f ≪≫ eqToIso (congrArg Y h)).inv else 0

@[simp] theorem singleProj_self {V : C} {j : J} (f : V ≅ Y j) : singleProj Y f j = f.hom := by
  simp [singleProj]
@[simp] theorem singleIncl_self {V : C} {j : J} (f : V ≅ Y j) : singleIncl Y f j = f.inv := by
  simp [singleIncl]

private theorem singleResolve [Fintype J] {V : C} {j : J} (f : V ≅ Y j) :
    ∑ t, singleProj Y f t ≫ singleIncl Y f t = 𝟙 _ := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h; simp [singleProj, h.symm]
  · simp

variable {G : Type*} [Group G] [Fintype G] [MonoidalCategory C]
  (X : Option G → C) [HasBiproduct (fun a : G => X (some a))]
  (v : ∀ a b : G, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
  (L : ∀ a : G, X (some a) ⊗ X none ≅ X none)
  (R : ∀ a : G, X none ⊗ X (some a) ≅ X none)
  (sq : X none ⊗ X none ≅ ⨁ fun a : G => X (some a))

def proj : ∀ (a b t : Option G), X a ⊗ X b ⟶ X t
  | some a, some b, t => singleProj X (v a b) t
  | some a, none, t => singleProj X (L a) t
  | none, some b, t => singleProj X (R b) t
  | none, none, some t => sq.hom ≫ biproduct.π _ t
  | none, none, none => 0

def incl : ∀ (a b t : Option G), X t ⟶ X a ⊗ X b
  | some a, some b, t => singleIncl X (v a b) t
  | some a, none, t => singleIncl X (L a) t
  | none, some b, t => singleIncl X (R b) t
  | none, none, some t => biproduct.ι (fun a : G => X (some a)) t ≫ sq.inv
  | none, none, none => 0

local notation "p" => proj X v L R sq
local notation "i" => incl X v L R sq

theorem resolve (a b : Option G) : ∑ t, p a b t ≫ i a b t = 𝟙 _ := by
  classical
  cases a with
  | some a =>
    cases b with
    | some b => exact singleResolve X (v a b)
    | none => exact singleResolve X (L a)
  | none =>
    cases b with
    | some b => exact singleResolve X (R b)
    | none =>
      rw [Fintype.sum_option]
      simpa [proj,incl,ThreeRedExtraction.splittingOfIso] using (ThreeRedExtraction.splittingOfIso sq).complete

omit [Fintype G] in
theorem proj_zero {a b t : Option G} (h : ¬ admissible a b t) : p a b t = 0 := by
  cases a <;> cases b <;> cases t <;> simp_all [admissible,proj,singleProj]
omit [Fintype G] in
theorem incl_zero {a b t : Option G} (h : ¬ admissible a b t) : i a b t = 0 := by
  cases a <;> cases b <;> cases t <;> simp_all [admissible,incl,singleIncl]
omit [Fintype G] in
theorem same {a b t : Option G} (h : admissible a b t) : i a b t ≫ p a b t = 𝟙 _ := by
  cases a <;> cases b <;> cases t <;> simp_all [admissible,incl,proj,singleIncl,singleProj]

omit [Fintype G] in
theorem different (a b : Option G) {s t : Option G} (h : s ≠ t) : i a b s ≫ p a b t = 0 := by
  by_cases hs : admissible a b s
  · by_cases ht : admissible a b t
    · cases a <;> cases b <;> cases s <;> cases t <;>
        simp_all [admissible,proj,incl,biproduct.ι_π]
    · rw [proj_zero X v L R sq ht, comp_zero]
  · rw [incl_zero X v L R sq hs, zero_comp]

end
end TYSemigroups.TYChannels
