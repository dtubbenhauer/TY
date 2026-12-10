import TYSemigroups.HopfLinks
import TYSemigroups.IdealDiagramTrace

/-! Naturality of local monodromy extends the transparency test through finite
biproducts and retracts. The local Hopf loop can equally be closed on the
included pair of ambient strands, at the black strand labelled by the ideal unit. -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace TYSemigroups.Diagram.Hopf
open Braiding ErasedWord
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => simpleSum J χ (τ := τ)
attribute [local instance] Braiding.reducedMonoidal
local instance centerPreadditive : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "G" => IdealRelabelling.sumInclusion I χ H
local notation "μ" => IdealRelabelling.sumInclusionTensor I χ H

/-- Including the double crossing into the ambient diagram category intertwines
it with the composite of the two actual ambient braiding components. -/
theorem included_monodromy (X Y : C) :
    (G).map (monodromy I χ c X Y) =
      (μ X Y).inv ≫ (c.app ((G).obj X) ((G).obj Y)).hom ≫
        (c.app ((G).obj Y) ((G).obj X)).hom ≫ (μ X Y).hom := by
  let hc := commutative_of_braiding I χ H c
  apply (cancel_epi (μ X Y).hom).mp
  rw [monodromy, Functor.map_comp, ← Category.assoc, local_restriction_inclusion I χ hc c]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, local_restriction_inclusion I χ hc c]

/-- The ambient pair closes at the actual local black strand, via the
tensor comparison to the local representative. -/
theorem included_link (j : LocalPivotalStructure χ H) (X Y : C) :
    IdealRelabelling.includedRightTrace I χ j (X := (G).toEssImage.obj (X ⊗ Y))
      ((μ X Y).inv ≫ (c.app ((G).obj X) ((G).obj Y)).hom ≫
        (c.app ((G).obj Y) ((G).obj X)).hom ≫ (μ X Y).hom) =
      (G).map (link I χ c j X Y) := by
  rw [← included_monodromy, IdealRelabelling.includedRightTrace_map]
  rfl

/-- A direct summand of a transparent object has trivial monodromy against
every local object. The two maps exhibit the actual retraction. -/
theorem transparent_retract {X Z : C} (i : Z ⟶ X) (p : X ⟶ Z) (h : i ≫ p = 𝟙 _)
    (hx : ∀ Y : C, monodromy I χ c X Y = 𝟙 _) : ∀ Y : C, monodromy I χ c Z Y = 𝟙 _ := by
  intro Y
  apply (monodromy_id_comm I χ c Z Y).mpr
  have hx' := (monodromy_id_comm I χ c X Y).mp (hx Y)
  have split : Y ◁ i ≫ Y ◁ p = 𝟙 (Y ⊗ Z) := by
    change (tensorLeft Y).map i ≫ (tensorLeft Y).map p = _
    rw [← Functor.map_comp, h]
    exact (tensorLeft Y).map_id Z
  calc
    _ = monodromy I χ c Y Z ≫ Y ◁ i ≫ Y ◁ p := by rw [split, Category.comp_id]
    _ = (Y ◁ i ≫ monodromy I χ c Y X) ≫ Y ◁ p := by
      rw [monodromy_natural_right, Category.assoc]
    _ = _ := by rw [hx', Category.comp_id, split]

/-- A finite biproduct is transparent precisely when each of its summands is.
This statement includes the zero object (the empty biproduct). -/
theorem transparent_biproduct_iff {n : ℕ} (U : Fin n → C) :
    (∀ Y : C, monodromy I χ c (⨁ U) Y = 𝟙 _) ↔
      (∀ i, ∀ Y : C, monodromy I χ c (U i) Y = 𝟙 _) := by
  constructor
  · intro h i
    exact transparent_retract I χ c (biproduct.ι U i) (biproduct.π U i) (biproduct.ι_π_self U i) h
  · intro h Y
    apply (monodromy_id_comm I χ c _ _).mpr
    let F := tensorLeft Y
    have e (i : Fin n) : F.map (biproduct.ι U i) ≫ monodromy I χ c Y (⨁ U) =
        F.map (biproduct.ι U i) := by
      change Y ◁ _ ≫ _ = Y ◁ _
      rw [monodromy_natural_right, (monodromy_id_comm I χ c _ _).mp (h i Y), Category.id_comp]
    have total : ∑ i, F.map (biproduct.π U i) ≫ F.map (biproduct.ι U i) = 𝟙 (Y ⊗ ⨁ U) := by
      simp_rw [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
      rfl
    calc
      _ = (∑ i, F.map (biproduct.π U i) ≫ F.map (biproduct.ι U i)) ≫ monodromy I χ c Y (⨁ U) := by
        rw [total]
        exact (Category.id_comp (monodromy I χ c Y (⨁ U))).symm
      _ = ∑ i, F.map (biproduct.π U i) ≫ F.map (biproduct.ι U i) := by
        simp only [Preadditive.sum_comp, Category.assoc, e]
      _ = _ := total

theorem transparent_iso_iff {X Z : C} (e : X ≅ Z) :
    (∀ Y : C, monodromy I χ c X Y = 𝟙 _) ↔ (∀ Y : C, monodromy I χ c Z Y = 𝟙 _) :=
  ⟨transparent_retract I χ c e.inv e.hom e.inv_hom_id,
   transparent_retract I χ c e.hom e.inv e.hom_inv_id⟩

end TYSemigroups.Diagram.Hopf
