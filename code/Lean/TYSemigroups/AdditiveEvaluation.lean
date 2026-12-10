import TYSemigroups.FixedBlockComposition
import Mathlib.CategoryTheory.Preadditive.Mat

/-! # The additive extension of fixed-comb evaluation

The additive envelope uses mathlib's matrix category. At each ambient root,
a biproduct takes the disjoint union of its channel indices.
-/

namespace TYSemigroups.Diagram

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w
noncomputable section
variable {L k : Type*} [Field k]

/-- The disjoint union of the channel copies in each degree. -/
def channelSum {J : Type} [Fintype J] (X : J → ChannelFamily.{u} L k) : ChannelFamily.{u} L k where
  index r := Σ j, (X j).index r

private def curry {J : Type} [Fintype J] (X : J → ChannelFamily.{u} L k) (r : L) :=
  LinearEquiv.piCurry k (fun j (_ : (X j).index r) => k)

/-- The projections read the indicated summand. The inclusions extend by zero. -/
def channelSumBicone {J : Type} [Fintype J] (X : J → ChannelFamily.{u} L k) : Bicone X := by
  classical
  refine { pt := channelSum X
           π := fun j r => (LinearMap.proj (R := k) (φ := fun m => (X m).index r → k) j).comp (curry X r).toLinearMap
           ι := fun j r => (curry X r).symm.toLinearMap.comp (LinearMap.single k (fun m => (X m).index r → k) j)
           ι_π := ?_ }
  intro i j
  by_cases h : i = j
  · subst j
    simp only [dif_pos rfl, eqToHom_refl]
    funext r
    apply LinearMap.ext
    intro z
    change (Pi.single i z : (j : J) → (X j).index r → k) i = z
    simp
  · rw [dif_neg h]
    funext r
    apply LinearMap.ext
    intro z
    change (Pi.single i z : (j : J) → (X j).index r → k) j = 0
    simp [Pi.single_eq_of_ne (Ne.symm h)]

/-- The projections and inclusions resolve the identity of the disjoint union. -/
def channelSumBilimit {J : Type} [Fintype J] (X : J → ChannelFamily.{u} L k) :
    (channelSumBicone X).IsBilimit := by
  classical
  apply isBilimitOfTotal
  funext r
  apply LinearMap.ext
  intro z
  funext a
  rcases a with ⟨i,p⟩
  change (∑ j : J, (fun a => ((channelSumBicone X).ι j a).comp ((channelSumBicone X).π j a) :
    TreeBasis.BlockHom k (channelSum X).index (channelSum X).index)) r z ⟨i,p⟩ = z ⟨i,p⟩
  simp only [Finset.sum_apply, LinearMap.sum_apply]
  change (∑ j, ((Pi.single j (fun q => z ⟨j,q⟩) : (j : J) → (X j).index r → k) i) p) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

instance channelFiniteBiproducts : HasFiniteBiproducts (ChannelFamily.{u} L k) where
  out _ :=  ⟨fun X => ⟨⟨channelSumBicone X, channelSumBilimit X⟩⟩⟩

/-- Compare mathlib's chosen finite biproduct with its explicit copy indices. -/
def channelSumIso {J : Type} [Fintype J] (X : J → ChannelFamily.{u} L k) :
    (⨁ X) ≅ channelSum X :=
  (biproduct.uniqueUpToIso X (channelSumBilimit X)).symm

section
variable {C : Type*} [Category C] [Preadditive C]
variable (F : C ⥤ ChannelFamily.{u} L k) [F.Additive]

/-- Apply a functor entrywise and form the matrix map of its finite biproducts. -/
def liftChannelFunctor : Mat_ C ⥤ ChannelFamily.{u} L k where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    classical
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_comp f g := by
    classical
    ext i j
    simp [Mat_.comp_apply, biproduct.matrix_π, biproduct.lift_desc]

instance liftChannelFunctor_additive : (liftChannelFunctor F).Additive where
  map_add := by
    intro X Y f g
    change biproduct.matrix _ = biproduct.matrix _ + biproduct.matrix _
    ext i j
    simp [Preadditive.add_comp, Preadditive.comp_add]

instance liftChannelFunctor_faithful [F.Faithful] : (liftChannelFunctor F).Faithful where
  map_injective {X Y} f g h := by
    apply Mat_.hom_ext
    intro i j
    apply F.map_injective
    have eq := congrArg (fun a => biproduct.ι (fun i => F.obj (X.X i)) i ≫ a ≫
      biproduct.π (fun j => F.obj (Y.X j)) j) h
    simpa [liftChannelFunctor] using eq

instance liftChannelFunctor_full [F.Full] : (liftChannelFunctor F).Full where
  map_surjective {X Y} f := by
    refine ⟨fun i j => F.preimage (biproduct.ι (fun a => F.obj (X.X a)) i ≫ f ≫ biproduct.π (fun a => F.obj (Y.X a)) j), ?_⟩
    change biproduct.matrix _ = f
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp [liftChannelFunctor]

/-- A one-term matrix recovers the original functor. -/
def liftChannelEmbeddingIso : Mat_.embedding C ⋙ liftChannelFunctor F ≅ F :=
  NatIso.ofComponents (fun X =>
    { hom := biproduct.desc fun _ => 𝟙 (F.obj X)
      inv := biproduct.lift fun _ => 𝟙 (F.obj X)
      hom_inv_id := by
        apply biproduct.hom_ext'
        rintro ⟨⟩
        apply biproduct.hom_ext
        rintro ⟨⟩
        change _ = biproduct.ι _ PUnit.unit ≫ (𝟙 (⨁ fun _ : PUnit => F.obj X)) ≫ biproduct.π _ PUnit.unit
        simp
      inv_hom_id := by simp [biproduct.lift_desc] })
    (fun f => by
      apply biproduct.hom_ext'
      rintro ⟨⟩
      simp [liftChannelFunctor, biproduct.lift_desc])

/-- The linear structure on matrices is entrywise. -/
instance matLinear (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C] :
    CategoryTheory.Linear R (Mat_ C) where
  homModule X Y := inferInstanceAs (Module R ((i : X.ι) → (j : Y.ι) → (X.X i ⟶ Y.X j)))
  smul_comp _ _ _ c f g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ z, (c • f i z) ≫ g z j) = c • ∑ z, f i z ≫ g z j
    simp [Finset.smul_sum]
  comp_smul _ _ _ f c g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ z, f i z ≫ (c • g z j)) = c • ∑ z, f i z ≫ g z j
    simp [Finset.smul_sum]

instance liftChannelFunctor_linear [CategoryTheory.Linear k C] [F.Linear k] :
    (liftChannelFunctor F).Linear k where
  map_smul {X Y} f c := by
    change biproduct.matrix (fun i j => F.map (c • f i j)) = c • biproduct.matrix (fun i j => F.map (f i j))
    ext i j
    simp

end

section Global

variable {A : Type v} {S : Type u} {k : Type w} [CommGroup A] [Semigroup S] [Fintype A]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "E" => fixedBlockFunctor I χ τ hτ

/-- Evaluation on finite formal sums of diagram words, including the zero sum. -/
abbrev additiveEvaluation : Mat_ (Object D) ⥤ ChannelFamily.{u} (Option S) k :=
  liftChannelFunctor E

/-- The finite-sum extension restricts to fixed-comb evaluation. -/
def additiveEvaluation_embedding : Mat_.embedding (Object D) ⋙ additiveEvaluation I χ τ hτ ≅ E :=
  liftChannelEmbeddingIso E

/-- The copy indices of a formal sum are the disjoint union in each ambient degree. -/
def additiveEvaluation_sumIso (M : Mat_ (Object D)) :
    (additiveEvaluation I χ τ hτ).obj M ≅ channelSum (fun j => (E).obj (M.X j)) :=
  channelSumIso _

/-- Each summand-to-summand entry is the original diagram evaluation. -/
theorem additiveEvaluation_component {M N : Mat_ (Object D)} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    biproduct.ι (fun a => (E).obj (M.X a)) i ≫ (additiveEvaluation I χ τ hτ).map f ≫
      biproduct.π (fun b => (E).obj (N.X b)) j = (E).map (f i j) := by
  exact biproduct.matrix_components _ i j

/-- One strand for each copy of each simple, indexed by a small finite ordinal. -/
def strandSum (X : ChannelFamily.{u} (Option S) k) : Mat_ (Object D) where
  ι := Fin (Fintype.card (Σ r, X.index r))
  X i := ⟨.one (((Fintype.equivFin (Σ r, X.index r)).symm i).1)⟩

private def copyAt (X : ChannelFamily.{u} (Option S) k) (r : Option S) :
    (Σ i : (Σ s, X.index s), FusionProjection I (.of i.1) r) ≃ X.index r where
  toFun := fun ⟨⟨s,c⟩,h⟩ => by cases h; exact c
  invFun c := ⟨⟨r,c⟩,.leaf r⟩
  left_inv := by rintro ⟨⟨s,c⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- A one-strand comb has its unique copy at its own degree. -/
def strandSumCopies (X : ChannelFamily.{u} (Option S) k) (r : Option S) :
    (channelSum fun j => (E).obj ((strandSum I χ τ X).X j)).index r ≃ X.index r :=
  (Equiv.sigmaCongrLeft (β := fun i : Σ s, X.index s => FusionProjection I (.of i.1) r)
    (Fintype.equivFin (Σ s, X.index s)).symm).trans (copyAt I X r)

/-- An isomorphism of copy indices induces a degree-preserving isomorphism. -/
def channelIsoOfCopies {L k : Type*} [Field k] {X Y : ChannelFamily.{u} L k}
    (e : ∀ r, X.index r ≃ Y.index r) : X ≅ Y where
  hom r := (LinearEquiv.funCongrLeft k k (e r).symm).toLinearMap
  inv r := (LinearEquiv.funCongrLeft k k (e r)).toLinearMap
  hom_inv_id := by funext r; apply LinearMap.ext; intro x; funext i; exact congrArg x ((e r).symm_apply_apply i)
  inv_hom_id := by funext r; apply LinearMap.ext; intro x; funext i; exact congrArg x ((e r).apply_symm_apply i)

/-- Splitting off all simple copies realizes any object of the target. -/
def strandSumIso (X : ChannelFamily.{u} (Option S) k) :
    (additiveEvaluation I χ τ hτ).obj (strandSum I χ τ X) ≅ X :=
  additiveEvaluation_sumIso I χ τ hτ _ ≪≫ channelIsoOfCopies (strandSumCopies I χ τ hτ X)

instance additiveEvaluation_essSurj : (additiveEvaluation I χ τ hτ).EssSurj where
  mem_essImage X := ⟨strandSum I χ τ X, ⟨strandSumIso I χ τ hτ X⟩⟩

instance additiveEvaluation_isEquivalence : (additiveEvaluation I χ τ hτ).IsEquivalence where

/-- The ordinary additive equivalence in Theorem 5D.3 for the nonempty presentation. -/
def additiveEvaluationEquivalence : Mat_ (Object D) ≌ ChannelFamily.{u} (Option S) k :=
  (additiveEvaluation I χ τ hτ).asEquivalence

end Global
end
end TYSemigroups.Diagram
