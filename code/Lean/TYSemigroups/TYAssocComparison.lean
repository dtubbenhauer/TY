import TYSemigroups.TYAssocProjections

/-! # The associativity square on triples of TY strands
The proof compares both morphisms on all right fusion trees and uses the
actual recoupling formula. The entries include all source and target channels.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)
private abbrev assocFunctor := (M.additiveEquivalence N).functor
local notation "F" => assocFunctor M N
local notation "X" => M.strand
local notation "Y" => N.strand
local notation "P" => channelProj M
local notation "Q" => channelProj N
local notation "s" => preservesStrand M N
variable (μ : ∀ U V : M.C, (assocFunctor M N).obj U ⊗ (assocFunctor M N).obj V ≅ (assocFunctor M N).obj (U ⊗ V))
  (nat : ∀ {U U' V V' : M.C} (f : U ⟶ U') (g : V ⟶ V'),
    ((assocFunctor M N).map f ⊗ (assocFunctor M N).map g) ≫ (μ U' V').hom = (μ U V).hom ≫ (assocFunctor M N).map (f ⊗ g))
  (hp : ∀ a b t : Option A, (μ (M.strand a) (M.strand b)).hom ≫ (assocFunctor M N).map (channelProj M a b t) ≫ (preservesStrand M N t).hom =
    ((preservesStrand M N a).hom ⊗ (preservesStrand M N b).hom) ≫ channelProj N a b t)

include nat hp in
private theorem mapFusionLeft (a b c t e : Option A) :
    ((μ (X a) (X b)).hom ▷ (F).obj (X c)) ≫ (μ (X a ⊗ X b) (X c)).hom ≫
      (F).map ((P a b e ▷ X c) ≫ P e c t) ≫ (s t).hom =
    (((s a).hom ⊗ (s b).hom) ⊗ (s c).hom) ≫ (Q a b e ▷ Y c) ≫ Q e c t := by
  have n := nat (P a b e) (𝟙 (X c))
  simp only [Functor.map_id, tensorHom_id] at n
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% n, hp]
  simp only [← tensorHom_id, ← Category.assoc, ← tensor_comp, Category.id_comp, Category.comp_id]
  rw [Category.assoc, hp]
  simp only [(F).map_id, Category.id_comp]

include nat hp in
private theorem mapFusionRight (a b c t j : Option A) :
    ((F).obj (X a) ◁ (μ (X b) (X c)).hom) ≫ (μ (X a) (X b ⊗ X c)).hom ≫
      (F).map ((X a ◁ P b c j) ≫ P a j t) ≫ (s t).hom =
    ((s a).hom ⊗ ((s b).hom ⊗ (s c).hom)) ≫ (Y a ◁ Q b c j) ≫ Q a j t := by
  have n := nat (𝟙 (X a)) (P b c j)
  simp only [Functor.map_id, id_tensorHom] at n
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% n, hp]
  simp only [← id_tensorHom, ← Category.assoc, ← tensor_comp, Category.id_comp, Category.comp_id]
  rw [Category.assoc, hp]
  simp only [(F).map_id, Category.id_comp]

include nat hp in
theorem associativity_of_channel_table
    (h : associatorTable M = associatorTable N) (a b c : Option A) :
    ((μ (X a) (X b)).hom ▷ (F).obj (X c)) ≫ (μ (X a ⊗ X b) (X c)).hom ≫
      (F).map (α_ (X a) (X b) (X c)).hom =
    (α_ ((F).obj (X a)) ((F).obj (X b)) ((F).obj (X c))).hom ≫
      ((F).obj (X a) ◁ (μ (X b) (X c)).hom) ≫ (μ (X a) (X b ⊗ X c)).hom := by
  apply ext_fusionRight M N a b c
  intro j t
  apply (cancel_mono (s t).hom).mp
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, M.recouple, h, Functor.map_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
    mapFusionLeft M N μ nat hp]
  rw [mapFusionRight M N μ nat hp]
  rw [← reassoc_of% associator_naturality (s a).hom (s b).hom (s c).hom, N.recouple]
  simp only [Preadditive.comp_sum, Linear.comp_smul, Category.assoc]

include nat in
/-- Equality of the eight actual coefficient types suffices for the strong
tensor functor's associativity law on simple triples. The tensorator must
extend the comparison built from the designated fusion vertices. -/
theorem simple_associativity_of_table
    (restrict : ∀ a b : Option A, μ (X a) (X b) = M.binaryComparison N a b)
    (h : associatorTable M = associatorTable N) (a b c : Option A) :
    ((μ (X a) (X b)).hom ▷ (F).obj (X c)) ≫ (μ (X a ⊗ X b) (X c)).hom ≫
      (F).map (α_ (X a) (X b) (X c)).hom =
    (α_ ((F).obj (X a)) ((F).obj (X b)) ((F).obj (X c))).hom ≫
      ((F).obj (X a) ◁ (μ (X b) (X c)).hom) ≫ (μ (X a) (X b ⊗ X c)).hom := by
  apply associativity_of_channel_table M N μ (@nat) _ h a b c
  intro x y t
  rw [restrict]
  exact binaryComparison_projection M N x y t

end
end TYSemigroups.TYChannels.Realization
