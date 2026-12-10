import TYSemigroups.PivotalCharacters
import TYSemigroups.ErasedMonoidalEquivalence
import TYSemigroups.AmbientRigidityCriterion
import TYSemigroups.ErasedEvaluationLinear

/-! Transport of tensor-compatible automorphisms of the identity across
evaluation, with the component formula on actual additive diagram objects. -/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

namespace TYSemigroups.Diagram.PivotalCharacters

section Transport
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Full] [F.Faithful]

private noncomputable def pullIso (g : MonoidalAut D) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => F.preimageIso (g.val.app (F.obj X))) (fun {X Y} f => by
    apply F.map_injective
    simpa using g.val.hom.naturality (F.map f))

omit [MonoidalCategory C] in
private theorem map_pullIso (g : MonoidalAut D) (X : C) :
    F.map ((pullIso F g).hom.app X) = g.val.hom.app (F.obj X) := F.map_preimage _

/-- Pull components back along a fully faithful strong monoidal functor.
Coherence follows by cancelling its unit and tensor comparison isomorphisms. -/
noncomputable def pullAut [F.Monoidal] (g : MonoidalAut D) : MonoidalAut C := by
  refine ⟨pullIso F g, ⟨?_, ?_⟩⟩
  · simp only [id_ε, Category.id_comp]
    apply F.map_injective
    rw [map_pullIso]
    change _ = F.map (𝟙 (𝟙_ C))
    rw [F.map_id]
    apply (cancel_epi (ε F)).mp
    have H := g.val.hom.naturality (ε F)
    have h := g.property.unit
    simp only [id_ε, Category.id_comp] at h
    simpa [h] using H
  · intro X Y
    simp only [id_μ, Category.id_comp, Category.comp_id]
    apply F.map_injective
    rw [map_pullIso]
    apply (cancel_epi (μ F X Y)).mp
    rw [← μ_natural, map_pullIso, map_pullIso]
    have H := g.val.hom.naturality (μ F X Y)
    have h := g.property.tensor (F.obj X) (F.obj Y)
    simp only [id_μ, Category.id_comp, Category.comp_id] at h
    simpa [h] using H

@[simp] theorem map_pullAut_app [F.Monoidal] (g : MonoidalAut D) (X : C) :
    F.map ((pullAut F g).val.hom.app X) = g.val.hom.app (F.obj X) := map_pullIso F g X

private theorem pullAut_roundtrip [F.Monoidal] (G : D ⥤ C) [G.Full] [G.Faithful] [G.Monoidal]
    (u : 𝟭 C ≅ F ⋙ G) (g : MonoidalAut C) : pullAut F (pullAut G g) = g := by
  apply Subtype.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply F.map_injective
  apply G.map_injective
  rw [map_pullAut_app, map_pullAut_app]
  apply (cancel_epi (u.hom.app X)).mp
  exact (g.val.hom.naturality (u.hom.app X)).trans (u.hom.naturality (g.val.hom.app X))

/-- Transport all monoidal natural automorphisms across an equivalence. -/
noncomputable def monoidalAutEquiv (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] :
    MonoidalAut C ≃ MonoidalAut D where
  toFun := pullAut e.inverse
  invFun := pullAut e.functor
  left_inv := pullAut_roundtrip e.functor e.inverse e.unitIso
  right_inv := pullAut_roundtrip e.inverse e.functor e.counitIso.symm

end Transport

universe u
variable {A : Type u} {k : Type*} [CommGroup A] [Fintype A] [Field k]
variable (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "E" => ErasedWord.evaluationEquivalence J χ τ hτ
local notation "D" => Mat_ (ErasedWord.Object (globalRelations J χ τ))

/-- Monoidal automorphisms of the identity on finite sums of local diagram words. -/
noncomputable abbrev LocalAut :=
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  MonoidalAut D

/-- The classification on actual finite sums of local diagram words. -/
noncomputable def localCharacterEquiv : LocalAut χ hτ ≃ {ρ : kˣ // ρ^2 = 1} := by
  letI := familyMonoidalCategory J χ hτ
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  letI := ErasedWord.additiveEvaluationMonoidal J χ hτ
  letI := (E).inverseMonoidal
  exact (monoidalAutEquiv E).trans (familyCharacterEquiv χ hτ)

/-- Evaluation of the automorphism with sign ρ acts as the identity on black
channels and as ρ on red channels of any finite direct sum. -/
theorem localCharacterEquiv_symm_app (ρ : {ρ : kˣ // ρ^2 = 1}) (M : D) :
    (E).functor.map (((localCharacterEquiv χ hτ).symm ρ).val.hom.app M) =
      diagonal (fun t => (colour ρ.val t : k)) ((E).functor.obj M) := by
  letI := familyMonoidalCategory J χ hτ
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  letI := ErasedWord.additiveEvaluationMonoidal J χ hτ
  letI := (E).inverseMonoidal
  exact map_pullAut_app (E).functor (signAut χ hτ ρ) M

local notation "S₀" => ErasedWord.simpleSum J χ (τ := τ)
local notation "B" => fixedBlockFunctor J χ τ hτ

private noncomputable def evaluatedSimpleIso (t : Option A) :
    (E).functor.obj (S₀ t) ≅ (B).obj ⟨.one t⟩ := by
  let M : Object (globalRelations J χ τ) := ⟨ErasedWord.rep (ErasedWord.strand t)⟩
  exact (additiveEvaluation_embedding J χ τ hτ).app M ≪≫
    (B).mapIso (eqToIso (congrArg (fun w => Object.mk (R := globalRelations J χ τ) w)
      (ErasedWord.rep_strand t)))

/-- On a singleton simple the sign is a scalar multiple of the diagram identity,
including the empty boundary representing the local group unit. -/
theorem localCharacterEquiv_symm_simple (ρ : {ρ : kˣ // ρ^2 = 1}) (t : Option A) :
    ((localCharacterEquiv χ hτ).symm ρ).val.hom.app (S₀ t) =
      (colour ρ.val t : k) • 𝟙 (S₀ t) := by
  apply (E).functor.map_injective
  rw [localCharacterEquiv_symm_app, Functor.map_smul]
  change _ = (colour ρ.val t : k) • (E).functor.map (𝟙 (S₀ t))
  rw [(E).functor.map_id]
  let i := evaluatedSimpleIso χ hτ t
  let g := rootIso (colour (A := A) ρ.val)
  have H := g.hom.naturality i.hom
  have h : g.hom.app ((B).obj ⟨.one t⟩) = (colour ρ.val t : k) • 𝟙 _ := by
    funext r
    apply LinearMap.ext
    intro v
    funext c
    change FusionProjection J (.of t) r at c
    cases c
    rfl
  apply (cancel_mono i.hom).mp
  change g.hom.app _ ≫ i.hom = _
  simp only [Functor.id_map] at H
  refine H.symm.trans ?_
  rw [h]
  simp

/-- Read the component on a simple strand starting with an arbitrary monoidal
natural automorphism, without first expressing it in the sign parametrization. -/
theorem localCharacterEquiv_simple (g : LocalAut χ hτ) (t : Option A) :
    g.val.hom.app (S₀ t) = (colour ((localCharacterEquiv χ hτ g).val) t : k) • 𝟙 (S₀ t) := by
  simpa using localCharacterEquiv_symm_simple χ hτ (localCharacterEquiv χ hτ g) t

end TYSemigroups.Diagram.PivotalCharacters
