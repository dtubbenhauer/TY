import TYSemigroups.TYModelKernels
import TYSemigroups.DiagramIdempotents
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Abelian structure of the actual reduced TY model

Every map has a generalized inverse degree by degree. The resulting split
projections give cokernels, normal monos and normal epis on diagram sums. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.TYChannels
open Diagram
noncomputable section
private theorem linear_inverse {k V W : Type*} [Field k] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) :
    ∃ g : W →ₗ[k] V, ∀ x, f (g (f x)) = f x := by
  let U := LinearMap.range f
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨i.comp p, fun x => ?_⟩
  have e : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  exact (congrArg (fun y => f (i y)) e).trans
    (congrArg Subtype.val (LinearMap.congr_fun hi (f.rangeRestrict x)))

private theorem channelInverse {L k : Type*} [Field k] {X Y : ChannelFamily L k} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  choose g hg using fun t => linear_inverse (f t)
  exact ⟨g,funext fun t => LinearMap.ext (hg t)⟩

variable {C : Type*} [Category C] [Preadditive C]
private def normalMonoOfInverse {X Y : C} (f : X ⟶ Y) [Mono f] (g : Y ⟶ X) (h : f ≫ g ≫ f = f) :
    NormalMono f := by
  let p := 𝟙 Y - g ≫ f
  have hz : f ≫ p = 0 := by simp [p, h]
  refine ⟨Y,p,hz,KernelFork.IsLimit.ofι' f hz ?_⟩
  intro Z k hk
  refine ⟨k ≫ g, ?_⟩
  simp only [p,Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at hk
  simpa only [Category.assoc] using hk.symm

private def normalEpiOfInverse {X Y : C} (f : X ⟶ Y) [Epi f] (g : Y ⟶ X) (h : f ≫ g ≫ f = f) :
    NormalEpi f := by
  let p := 𝟙 X - f ≫ g
  have hz : p ≫ f = 0 := by simp [p, h]
  refine ⟨X,p,hz,CokernelCofork.IsColimit.ofπ' f hz ?_⟩
  intro Z k hk
  refine ⟨g ≫ k, ?_⟩
  simp only [p,Preadditive.sub_comp,Category.id_comp,Category.assoc,sub_eq_zero] at hk
  exact hk.symm

private theorem cokernelOfInverse [IsIdempotentComplete C] {X Y : C} (f : X ⟶ Y)
    (g : Y ⟶ X) (h : f ≫ g ≫ f = f) : HasCokernel f := by
  let s := 𝟙 Y - g ≫ f
  have hfs : f ≫ s = 0 := by simp [s,h]
  have hs : s ≫ s = s := by
    change (𝟙 Y - g ≫ f) ≫ s = s
    simp [Preadditive.sub_comp,Category.assoc,hfs]
  obtain ⟨Z,i,p,hip,hpi⟩ := IsIdempotentComplete.idempotents_split Y s hs
  have hfp : f ≫ p = 0 := by
    calc f ≫ p = f ≫ (p ≫ i) ≫ p := by simp [hip]
         _ = 0 := by rw [hpi, ← Category.assoc,hfs,zero_comp]
  refine HasColimit.mk ⟨_,CokernelCofork.IsColimit.ofπ p hfp (fun {_} k _ => i ≫ k) ?_ ?_⟩
  · intro W k hk
    rw [← Category.assoc,hpi]
    simp [s,Category.assoc,hk]
  · intro W k hk u hu
    change u = i ≫ k
    rw [← hu, ← Category.assoc, hip, Category.id_comp]

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k] (χ : TYBicharacter A k)
  {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "I" => GroupIdeal.whole A
local notation "M" => Mat_ (ErasedWord.Object (globalRelations I χ τ))

/-- Every morphism in the actual additive model admits a generalized inverse. -/
theorem model_generalizedInverse {X Y : M} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let F := (ErasedWord.evaluationEquivalence I χ τ hn.out).functor
  obtain ⟨g,hg⟩ := channelInverse (F.map f)
  exact ⟨F.preimage g,F.map_injective (by simpa using hg)⟩

/-- Monomorphisms of reduced diagram sums split. -/
theorem modelSplitMonoCategory : SplitMonoCategory M where
  isSplitMono_of_mono f _ := by
    obtain ⟨g,h⟩ := model_generalizedInverse χ f
    exact .mk' ⟨g,(cancel_mono f).mp (by simpa [Category.assoc] using h)⟩

/-- Epimorphisms of reduced diagram sums split. -/
theorem modelSplitEpiCategory : SplitEpiCategory M where
  isSplitEpi_of_epi f _ := by
    obtain ⟨g,h⟩ := model_generalizedInverse χ f
    exact .mk' ⟨g,(cancel_epi f).mp (by simpa using h)⟩

/-- The actual category of finite sums of reduced TY diagrams is abelian. -/
def modelAbelian : Abelian M := by
  letI := modelHasKernels (τ:=τ) χ
  letI := reducedDiagram_idempotentComplete I χ hn.out
  letI : HasCokernels M := ⟨fun f => by obtain ⟨g,h⟩ := model_generalizedInverse χ f; exact cokernelOfInverse f g h⟩
  exact {
    normalMonoOfMono := fun f _ => by obtain ⟨g,h⟩ := model_generalizedInverse χ f; exact ⟨normalMonoOfInverse f g h⟩
    normalEpiOfEpi := fun f _ => by obtain ⟨g,h⟩ := model_generalizedInverse χ f; exact ⟨normalEpiOfInverse f g h⟩ }

end
end TYSemigroups.TYChannels
