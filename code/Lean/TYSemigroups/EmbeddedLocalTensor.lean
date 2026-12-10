import TYSemigroups.IdealRelabelling
import TYSemigroups.ErasedSumTensor
import TYSemigroups.AdditiveAssociatorNaturality

/-! The inclusion of the local additive category into the ambient additive
diagram category uses the ideal inclusion on every vertex. Its comparison
first identifies the relabelled words, then contracts a local unit at a
boundary when one of the local factors was empty. -/
open CategoryTheory

namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
  [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
  (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "F" => functor (includeIdeal I) χ τ hτ
local notation "E" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)

/-- Finite sums of local reduced words, interpreted in the ambient diagrams
via their positive representatives. -/
noncomputable abbrev sumInclusion :=
  E ⋙ (F).mapMat_

instance : (sumInclusion I χ hτ).Full where
  map_surjective g := ⟨fun i j => (F).preimage (g i j), by
    ext i j
    exact (F).map_preimage _⟩

instance : (sumInclusion I χ hτ).Faithful where
  map_injective {X Y f g} h := by
    apply Mat_.hom_ext
    intro i j
    apply (F).map_injective
    exact congrFun (congrFun h i) j

noncomputable def positiveComparison (M N : Mat_ (Object D₀)) :
    sumTensorObj D ((F).mapMat_.obj M) ((F).mapMat_.obj N) ≅
      (F).mapMat_.obj (sumTensorObj D₀ M N) :=
  permuteIso (Equiv.refl (M.ι × N.ι)) (fun i =>
    eqToIso (congrArg (Object.mk (R := D))
      ((includeIdeal I).append (M.X i.1).word (N.X i.2).word).symm))

omit [Fintype S] in
private theorem conjugate {U V X Y : Word S} (hx : U=X) (hy : V=Y) (f : Hom D U V) :
    eqToHom (congrArg (Object.mk (R := D)) hx) ≫ (castQ hx hy f : Object.mk X ⟶ Object.mk Y) =
    (f : Object.mk U ⟶ Object.mk V) ≫ eqToHom (congrArg (Object.mk (R := D)) hy) := by
  subst X Y
  simp [castQ]

theorem positiveComparison_natural {M N P Q : Mat_ (Object D₀)}
    (f : M ⟶ P) (g : N ⟶ Q) :
    (positiveComparison I χ hτ M N).hom ≫ (F).mapMat_.map (sumTensorMap D₀ f g) =
    sumTensorMap D ((F).mapMat_.map f) ((F).mapMat_.map g) ≫ (positiveComparison I χ hτ P Q).hom := by
  apply permute_naturality
  intro i j
  have h := (includeIdeal I).map_tensor χ τ hτ (f i.1 j.1) (g i.2 j.2)
  let hx := ((includeIdeal I).append (M.X i.1).word (N.X i.2).word).symm
  let hy := ((includeIdeal I).append (P.X j.1).word (Q.X j.2).word).symm
  change eqToHom (congrArg (Object.mk (R:=D)) hx) ≫ ((includeIdeal I).mapHom χ τ hτ _ _ (tensorQ D₀ (f i.1 j.1) (g i.2 j.2)) : Object.mk (R:=D) _ ⟶ Object.mk _) =
    (_ : Object.mk (R:=D) _ ⟶ Object.mk _) ≫ eqToHom (congrArg (Object.mk (R:=D)) hy)
  rw [h]
  exact conjugate I χ _ _ _

/-- The tensor comparison to the actual ambient juxtaposition. For local
empty boundaries this is built from the fusion and splitting vertices at e. -/
noncomputable def sumInclusionTensor (M N : Mat_ (ErasedWord.Object D₀)) :
    sumTensorObj D ((sumInclusion I χ hτ).obj M) ((sumInclusion I χ hτ).obj N) ≅
      (sumInclusion I χ hτ).obj (ErasedWord.sumTensorObj D₀ M N) :=
  positiveComparison I χ hτ ((E).obj M) ((E).obj N) ≪≫
    (F).mapMat_.mapIso (ErasedWord.sumAppendContract J χ τ M N)

/-- Naturality for arbitrary finite matrices of local diagram morphisms. -/
theorem sumInclusionTensor_natural {M N P Q : Mat_ (ErasedWord.Object D₀)}
    (f : M ⟶ P) (g : N ⟶ Q) :
    (sumInclusionTensor I χ hτ M N).hom ≫ (sumInclusion I χ hτ).map (ErasedWord.sumTensorMap D₀ f g) =
    sumTensorMap D ((sumInclusion I χ hτ).map f) ((sumInclusion I χ hτ).map g) ≫
      (sumInclusionTensor I χ hτ P Q).hom := by
  change (_ ≫ (F).mapMat_.map _) ≫ (F).mapMat_.map _ = _ ≫ _ ≫ (F).mapMat_.map _
  rw [Category.assoc, ← Functor.map_comp, ErasedWord.sumAppendContract_natural,
    Functor.map_comp, ← Category.assoc, positiveComparison_natural, Category.assoc]
  rfl

end TYSemigroups.Diagram.IdealRelabelling
