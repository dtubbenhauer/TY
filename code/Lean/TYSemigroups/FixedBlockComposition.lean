import TYSemigroups.FixedTreeBasis
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Composition of presented diagrams is composition of the fixed-comb block
maps. Each original ambient root retains its own degree. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "E" => fixedTreeEvaluation I χ τ hτ
attribute [local instance] CombFamily.finiteIndex

private theorem entry {U V : Word S} (f : Hom D U V) (r : Option S) (i : (fixedComb D).Index U r) (j : (fixedComb D).Index V r) :
    E U V f r (Pi.basisFun k _ i) j = fixedCoefficients I χ τ hτ U V f ⟨r,i,j⟩ :=
  congrFun ((TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).apply_symm_apply _) ⟨r,i,j⟩

open scoped Classical in
private theorem pair_entry {U V : Word S} (p : FixedPairs I χ τ U V) (r : Option S)
    (i : (fixedComb D).Index U r) (j : (fixedComb D).Index V r) :
    E U V (fixedPairMap I χ τ U V p) r (Pi.basisFun k _ i) j =
      if (⟨r,i,j⟩ : FixedPairs I χ τ U V) = p then 1 else 0 := by
  rw [entry]
  exact TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ U V) p ⟨r,i,j⟩

/-- Evaluation of a straight word is the identity on every root block. -/
theorem fixedTreeEvaluation_id (U : Word S) (r : Option S) :
    E U U (ofRaw D (Raw.id U)) r = LinearMap.id := by
  classical
  apply (Pi.basisFun k ((fixedComb D).Index U r)).ext
  intro i
  funext j
  rw [entry]
  change rootScalar I χ τ hτ r (compQ D (compQ D ((fixedComb D).J i) (ofRaw D (Raw.id U))) ((fixedComb D).P j)) =
    Pi.basisFun k _ i j
  rw [compQ_id_right]
  by_cases hij : i = j
  · subst j
    simp [(fixedComb D).cancel]
  · simp [(fixedComb D).off i j hij, Pi.single_apply, Ne.symm hij]

private def postBlock {L : Type*} {X Y Z : L → Type*} (g : TreeBasis.BlockHom k Y Z) :
    TreeBasis.BlockHom k X Y →ₗ[k] TreeBasis.BlockHom k X Z where
  toFun f r := (g r).comp (f r)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Stacking is ordinary composition on each root block. -/
theorem fixedTreeEvaluation_comp {U V W : Word S} (f : Hom D U V) (g : Hom D V W) (r : Option S) :
    E U W (compQ D f g) r = (E V W g r).comp (E U V f r) := by
  classical
  have law : (E U W).comp ((compQ D).flip g) = (postBlock (E V W g)).comp (E U V) := by
    apply (fixedTreeBasis I χ τ hτ U V).ext
    rintro ⟨a,i,j⟩
    rw [fixedTreeBasis_apply]
    funext b
    apply (Pi.basisFun k ((fixedComb D).Index U b)).ext
    intro i'
    funext j'
    change E U W (compQ D (fixedPairMap I χ τ U V ⟨a,i,j⟩) g) b (Pi.basisFun k _ i') j' =
      E V W g b (E U V (fixedPairMap I χ τ U V ⟨a,i,j⟩) b (Pi.basisFun k _ i')) j'
    rw [entry]
    change rootScalar I χ τ hτ b
      (compQ D (compQ D ((fixedComb D).J i') (compQ D (compQ D ((fixedComb D).P i) ((fixedComb D).J j)) g)) ((fixedComb D).P j')) = _
    rw [compQ_assoc D ((fixedComb D).P i), ← compQ_assoc D ((fixedComb D).J i') ((fixedComb D).P i)]
    by_cases hab : b = a
    · subst b
      by_cases hii : i' = i
      · subst i'
        have col : E U V (fixedPairMap I χ τ U V ⟨a,i,j⟩) a (Pi.basisFun k _ i) = Pi.basisFun k _ j := by
          funext n
          rw [pair_entry]
          by_cases hn : n = j <;> simp [hn, Pi.single_apply]
        rw [(fixedComb D).cancel, compQ_id_left, col, entry]
        rfl
      · have col : E U V (fixedPairMap I χ τ U V ⟨a,i,j⟩) a (Pi.basisFun k _ i') = 0 := by
          funext n
          rw [pair_entry]
          simp [hii]
        rw [(fixedComb D).off i' i hii, col]
        simp
    · have col : E U V (fixedPairMap I χ τ U V ⟨a,i,j⟩) b (Pi.basisFun k _ i') = 0 := by
        funext n
        have hn : (⟨b,i',n⟩ : FixedPairs I χ τ U V) ≠ ⟨a,i,j⟩ := fun h => hab (congrArg Sigma.fst h)
        rw [pair_entry, if_neg hn]
        rfl
      rw [(fixedComb D).other i' i hab, col]
      simp
  exact congrFun (DFunLike.congr_fun law f) r


open CategoryTheory

universe u

/-- A finite family of channel indices at each ambient degree. Morphisms are
degree-preserving linear maps of the corresponding coordinate spaces. -/
structure ChannelFamily (L : Type*) (k : Type*) [Field k] where
  index : L → Type u
  [finiteIndex : ∀ r, Fintype (index r)]

attribute [instance] ChannelFamily.finiteIndex

instance channelCategory (L : Type*) (k : Type*) [Field k] : Category (ChannelFamily.{u} L k) where
  Hom X Y := TreeBasis.BlockHom k X.index Y.index
  id _ _ := LinearMap.id
  comp f g r := (g r).comp (f r)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance channelPreadditive (L : Type*) (k : Type*) [Field k] : Preadditive (ChannelFamily.{u} L k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (TreeBasis.BlockHom k X.index Y.index))
  add_comp _ _ _ f g h := by
    funext r
    exact LinearMap.comp_add _ _ _
  comp_add _ _ _ f g h := by
    funext r
    exact LinearMap.add_comp _ _ _

instance channelLinear (L : Type*) (k : Type*) [Field k] :
    CategoryTheory.Linear k (ChannelFamily.{u} L k) where
  homModule X Y := inferInstanceAs (Module k (TreeBasis.BlockHom k X.index Y.index))
  smul_comp _ _ _ c f g := by
    funext r
    exact LinearMap.comp_smul _ _ _
  comp_smul _ _ _ f c g := by
    funext r
    exact LinearMap.smul_comp _ _ _

/-- The fully faithful ordinary linear functor of the nonempty-word tree-basis
theorem, with the original ambient roots as degrees. -/
noncomputable def fixedBlockFunctor : Object D ⥤ ChannelFamily (Option S) k where
  obj U := ⟨(fixedComb D).Index U.word⟩
  map {U V} := E U.word V.word
  map_id U := funext (fixedTreeEvaluation_id I χ τ hτ U.word)
  map_comp f g := funext (fixedTreeEvaluation_comp I χ τ hτ f g)

instance fixedBlockFunctor_additive : (fixedBlockFunctor I χ τ hτ).Additive where
  map_add {U V} f g := (E U.word V.word).map_add f g

instance fixedBlockFunctor_linear : (fixedBlockFunctor I χ τ hτ).Linear k where
  map_smul {U V} f c := (E U.word V.word).map_smul c f

instance fixedBlockFunctor_full : (fixedBlockFunctor I χ τ hτ).Full where
  map_surjective {U V} := (fixedTreeEvaluation_bijective I χ τ hτ U.word V.word).surjective

instance fixedBlockFunctor_faithful : (fixedBlockFunctor I χ τ hτ).Faithful where
  map_injective {U V} := (fixedTreeEvaluation_bijective I χ τ hτ U.word V.word).injective

end TYSemigroups.Diagram
