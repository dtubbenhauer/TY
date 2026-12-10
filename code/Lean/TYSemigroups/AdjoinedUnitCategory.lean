import TYSemigroups.AdjoinedUnit
import TYSemigroups.ErasedMonoidalEquivalence
import TYSemigroups.RedTowerRelabelling
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.FixedTreeBasis
import Mathlib.CategoryTheory.Products.Basic

/-! The additive decomposition and unchanged red endomorphisms in Proposition
3C.9. The global root is the newly adjoined black unit. The old red root and
the old black group belong to the second factor. -/
open CategoryTheory
namespace TYSemigroups.AdjoinedUnit
open Diagram
universe u v
variable (A : Type u) (k : Type v) [Field k]

private abbrev Fam (L : Type*) := ChannelFamily.{u} L k

def oldLabel : Option A → Option (WithOne A) := Option.map (fun a : A => (a : WithOne A))

/-- Split the finite-dimensional coordinate spaces by the two disjoint
root sets. No choice of bases beyond those of the channel model is made. -/
def split : Fam.{u} k (Option (WithOne A)) ⥤ Fam.{u} k PUnit.{u+1} × Fam.{u} k (Option A) where
  obj X := (⟨fun _ => X.index (some (1 : WithOne A))⟩,⟨fun a => X.index (oldLabel A a)⟩)
  map f := (fun _ => f (some (1 : WithOne A)),fun a => f (oldLabel A a))
  map_id _ := rfl
  map_comp _ _ := rfl

instance splitFaithful : (split A k).Faithful where
  map_injective {X Y f g} e := by
    funext t
    cases t with
    | none => exact congrFun (congrArg Prod.snd e) none
    | some s =>
      induction s using WithOne.recOneCoe with
      | one => exact congrFun (congrArg Prod.fst e) PUnit.unit
      | coe a => exact congrFun (congrArg Prod.snd e) (some a)

private def glueAt {C : Option (WithOne A) → Type*}
    (new : C (some (1 : WithOne A))) (old : ∀ t, C (oldLabel A t)) :
    (t : Option (WithOne A)) → C t
  | none => old none
  | some none => new
  | some (some a) => old (some a)

instance splitFull : (split A k).Full where
  map_surjective {X Y} f := by
    let g : X ⟶ Y := glueAt A (C := fun t => (X.index t → k) →ₗ[k] (Y.index t → k))
      (f.1 PUnit.unit) f.2
    refine ⟨g,Prod.ext ?_ ?_⟩
    · funext ⟨⟩
      rfl
    · funext t
      cases t <;> rfl

/-- The decomposition of the Hom-space is linear, with componentwise
addition and scalar multiplication on the two factors. -/
noncomputable def splitHomLinearEquiv (X Y : Fam.{u} k (Option (WithOne A))) :
    (X ⟶ Y) ≃ₗ[k] (((split A k).obj X).1 ⟶ ((split A k).obj Y).1) ×
                     (((split A k).obj X).2 ⟶ ((split A k).obj Y).2) :=
  let L : (X ⟶ Y) →ₗ[k] (((split A k).obj X).1 ⟶ ((split A k).obj Y).1) ×
                         (((split A k).obj X).2 ⟶ ((split A k).obj Y).2) :=
    { toFun := fun f => ((fun _ => f (some (1 : WithOne A))), fun t => f (oldLabel A t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  LinearEquiv.ofBijective L ⟨fun _ _ e => (split A k).map_injective e,
    fun g => (split A k).map_surjective (X := X) (Y := Y) g⟩

private def joined (V : Fam.{u} k PUnit.{u+1}) (W : Fam.{u} k (Option A)) : Fam.{u} k (Option (WithOne A)) where
  index := glueAt A (V.index PUnit.unit) W.index
  finiteIndex t := by
    rcases t with _ | (_|a) <;> dsimp [glueAt,oldLabel] <;> infer_instance

instance splitEssSurj : (split A k).EssSurj where
  mem_essImage X := by
    refine ⟨joined A k X.1 X.2, ⟨Iso.prod (channelIsoOfCopies ?_) (channelIsoOfCopies ?_)⟩⟩
    · rintro ⟨⟩
      exact Equiv.refl _
    · intro t
      cases t <;> exact Equiv.refl _

instance splitEquivalence : (split A k).IsEquivalence where

variable {A k} [CommGroup A] [Fintype A] (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2=1)
open scoped AdjoinedUnit
local notation "J" => ideal A
local notation "D" => globalRelations J χ τ
local notation "D₀" => globalRelations (GroupIdeal.whole A) χ τ

/-- The additive equivalence Vec ⊕ C for the *actual reduced diagrams*,
with Vec in finite coordinate spaces and C in the old TY channel model. -/
noncomputable def additiveDecomposition : Mat_ (ErasedWord.Object D) ≌
    Fam.{u} k PUnit.{u+1} × Fam.{u} k (Option A) :=
  (ErasedWord.evaluationEquivalence J χ τ H).trans (split A k).asEquivalence

/-- Identify the second direct summand with the original reduced TY diagram
category, including its old tensor unit. -/
noncomputable def vecPlusTY : Mat_ (ErasedWord.Object D) ≌
    Fam.{u} k PUnit.{u+1} × Mat_ (ErasedWord.Object D₀) :=
  (additiveDecomposition χ H).trans ((@CategoryTheory.Equivalence.refl (Fam.{u} k PUnit.{u+1}) _).prod
    (ErasedWord.evaluationEquivalence (GroupIdeal.whole A) χ τ H).symm)

open CategoryTheory.Limits MonoidalCategory
open Diagram.ErasedWord

private abbrev C := Mat_ (ErasedWord.Object D)
local notation "B" => simpleSum J χ (τ := τ)

include H in
/-- Distinct singleton roots have zero morphisms, in particular between
the newly adjoined unit and every old simple in either direction. -/
theorem distinct_hom_zero {x y : Option (WithOne A)} (hne : x ≠ y) (f : B x ⟶ B y) : f = 0 := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  suffices h : ∀ g : Diagram.Hom D (rep (strand x)) (rep (strand y)), g = 0 from h _
  rw [rep_strand, rep_strand]
  intro g
  apply (fixedTreeBasis J χ τ H (.one x) (.one y)).repr.injective
  ext i
  obtain ⟨t,p,q⟩ := i
  change FusionProjection J (.of x) t at p
  change FusionProjection J (.of y) t at q
  cases p
  cases q
  exact (hne rfl).elim

variable [hn : Fact ((Fintype.card A : k)*τ^2=1)]
noncomputable local instance : MonoidalCategory (C χ (τ := τ)) := additiveMonoidalCategory J χ hn.out

/-- The tensor unit really is the newly adjoined label, represented by the empty word. -/
theorem newUnit : B (some (1 : WithOne A)) = 𝟙_ (C χ (τ := τ)) := by
  change (Mat_.embedding (ErasedWord.Object D)).obj ⟨strand (some (1 : WithOne A))⟩ =
    (Mat_.embedding (ErasedWord.Object D)).obj ⟨[]⟩
  rw [strand_unit]

private noncomputable def uniqueFusionIso (x y : Option (WithOne A)) (o : outputs J x y)
    (unique : ∀ j : outputs J x y, j=o) : B x ⊗ B y ≅ B o.val where
  hom := simpleFusionP J χ x y o
  inv := simpleFusionI J χ x y o
  inv_hom_id := simpleFusion_cancel J χ x y o
  hom_inv_id := by
    haveI : Subsingleton (outputs J x y) := ⟨fun a b => (unique a).trans (unique b).symm⟩
    simpa only [Fintype.sum_subsingleton _ o] using simpleFusion_complete J χ (τ := τ) x y

noncomputable def blackRedIso (s : WithOne A) : B (some s) ⊗ B none ≅ B none :=
  uniqueFusionIso χ (some s) none ⟨none,by classical simp [outputs,FusionRules.simple]⟩
    (fun ⟨_,h⟩ => Subtype.ext (by simpa [outputs,FusionRules.simple] using h))

noncomputable def redBlackIso (s : WithOne A) : B none ⊗ B (some s) ≅ B none :=
  uniqueFusionIso χ none (some s) ⟨none,by classical simp [outputs,FusionRules.simple]⟩
    (fun ⟨_,h⟩ => Subtype.ext (by simpa [outputs,FusionRules.simple] using h))

/-- The red pair splits as the biproduct of exactly the old black roots.
Its projections and inclusions are the generating fusion diagrams. -/
noncomputable def redSquareIso : B none ⊗ B none ≅ ⨁ (fun i : Fin (Fintype.card A) =>
    B (some ((J).incl ((Fintype.equivFin A).symm i)))) := by
  classical
  let e := (Fintype.equivFin A).symm
  let X (i : Fin (Fintype.card A)) := B (some ((J).incl (e i)))
  let p (i : Fin (Fintype.card A)) : B none ⊗ B none ⟶ X i :=
    simpleFusionP J χ none none (ThreeRedTrees.redChannels (e i))
  let v (i : Fin (Fintype.card A)) : X i ⟶ B none ⊗ B none :=
    simpleFusionI J χ none none (ThreeRedTrees.redChannels (e i))
  refine ⟨biproduct.lift p,biproduct.desc v,?_,?_⟩
  · rw [biproduct.lift_desc]
    have h := simpleFusion_complete J χ (τ := τ) none none
    rw [← (ThreeRedTrees.redChannels (I := J)).sum_comp, ← e.sum_comp] at h
    exact h
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [biproduct.ι_desc_assoc, Category.id_comp, Category.assoc, biproduct.lift_π]
    by_cases h : i=j
    · subst j
      rw [biproduct.ι_π_self]
      exact simpleFusion_cancel J χ none none _
    · rw [biproduct.ι_π_ne X h]
      apply distinct_hom_zero χ hn.out
      exact fun h' => h (e.injective ((J).incl_injective (Option.some.inj h')))

private noncomputable def localEndHom (U : Word A) :
    RedSites.EndWord D₀ U →ₐ[k] RedSites.EndWord D ((IdealRelabelling.includeIdeal J).word U) :=
  let F := IdealRelabelling.includeIdeal J
  AlgHom.ofLinearMap (F.mapHom χ τ H U U) ((F.functor χ τ H).map_id ⟨U⟩)
    (fun f g => (F.functor χ τ H).map_comp (X := ⟨U⟩) (Y := ⟨U⟩) (Z := ⟨U⟩) g f)

/-- Relabelling by the ideal inclusion gives the algebra isomorphism on all
positive red powers. This is the map on genuine diagrams, even when n=1. -/
noncomputable def redEndEquiv (n : ℕ) (hn : 0 < n) :
    RedSites.EndWord D₀ (Word.redPower n hn) ≃ₐ[k] RedSites.EndWord D (Word.redPower n hn) := by
  let F := IdealRelabelling.includeIdeal J
  let U : Word A := Word.redPower n hn
  let G := F.functor χ τ H
  have h : F.word U = Word.redPower n hn := by
    simp [U,IdealRelabelling.word,Word.redPower,IdealRelabelling.lbl]
  have bij : Function.Bijective (localEndHom χ H U) := by
    change Function.Bijective (G.map (X := Object.mk (R := D₀) U) (Y := Object.mk (R := D₀) U))
    exact ⟨G.map_injective,G.map_surjective⟩
  let e := AlgEquiv.ofBijective (localEndHom χ H U) bij
  have castBij {U V : Word (WithOne A)} (h : U=V) : Function.Bijective (RedSites.castEnd D h) := by
    subst V
    exact Function.bijective_id
  exact e.trans (AlgEquiv.ofBijective (RedSites.castEnd D h) (castBij h))

theorem redEndEquiv_apply (n : ℕ) (hn : 0 < n)
    (f : RedSites.EndWord D₀ (Word.redPower n hn)) :
    redEndEquiv χ H n hn f = RedSites.redRelabel (IdealRelabelling.includeIdeal J) χ n hn f := rfl

end TYSemigroups.AdjoinedUnit
