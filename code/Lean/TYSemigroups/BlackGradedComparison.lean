import TYSemigroups.BlackGradedSums
import TYSemigroups.AdditiveEvaluation

/-! Extending a strong semigroupal equivalence to matrices. All comparisons,
including the associativity square, are proved entrywise. The functor works
also when the Hom universes of the two categories differ. -/
open CategoryTheory
namespace TYSemigroups.Semigroupal
open Diagram (permuteMap permuteIso permute_naturality)
open MatTensor

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

/-- Evaluation of a matrix over the source, entry by entry. -/
noncomputable def entryFunctor : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι, fun i => F.obj (M.X i)⟩
  map f i j := F.map (f i j)
  map_id M := by
    classical
    apply Mat_.hom_ext
    intro i j
    by_cases h : i = j
    · subst j; simp
    · rw [Mat_.id_apply_of_ne M i j h, F.map_zero, Mat_.id_apply_of_ne _ i j h]
  map_comp f g := by
    apply Mat_.hom_ext
    intro i j
    simp

instance : (entryFunctor F).Additive where
  map_add := by intro X Y f g; apply Mat_.hom_ext; intro i j; exact F.map_add ..

instance (k : Type*) [CommSemiring k] [Linear k C] [Linear k D] [F.Linear k] :
    (entryFunctor F).Linear k where
  map_smul := by intro X Y f a; apply Mat_.hom_ext; intro i j; exact F.map_smul ..

instance [F.Faithful] : (entryFunctor F).Faithful where
  map_injective {_ _} _ _ h := Mat_.hom_ext _ _ fun i j =>
    F.map_injective (congrFun (congrFun h i) j)

noncomputable instance [F.Full] : (entryFunctor F).Full where
  map_surjective f := ⟨fun i j => F.preimage (f i j), Mat_.hom_ext _ _ fun _ _ => F.map_preimage _⟩

noncomputable instance [F.EssSurj] : (entryFunctor F).EssSurj where
  mem_essImage M := ⟨⟨M.ι, fun i => F.objPreimage (M.X i)⟩, ⟨permuteIso (Equiv.refl M.ι)
    (fun i => F.objObjPreimageIso (M.X i))⟩⟩

instance [F.IsEquivalence] : (entryFunctor F).IsEquivalence where

theorem entryFunctor_permute {M N : Mat_ C} (e : M.ι ≃ N.ι) (a : ∀ i, M.X i ⟶ N.X (e i)) :
    (entryFunctor F).map (permuteMap e a) =
      permuteMap (M := (entryFunctor F).obj M) (N := (entryFunctor F).obj N) e
        (fun i => F.map (a i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  change F.map (permuteMap e a i j) = _
  by_cases h : e i = j
  · subst j; simp [permuteMap]; exact (if_pos rfl).symm
  · simp [permuteMap, h]; split_ifs with hh <;> first | exact (h hh).elim | rfl

variable {F} {P : Semigroupal C} {Q : Semigroupal D} (hP : Biadditive P) (hQ : Biadditive Q)
variable (K : P.Comparison Q F)

noncomputable def Comparison.sumIso (M N : Mat_ C) :
    MatTensor.obj Q ((entryFunctor F).obj M) ((entryFunctor F).obj N) ≅
      (entryFunctor F).obj (MatTensor.obj P M N) :=
  permuteIso (Equiv.refl (M.ι × N.ι)) (fun i => K.μ (M.X i.1) (N.X i.2))

theorem Comparison.sumIso_hom (M N : Mat_ C) :
    (K.sumIso M N).hom = permuteMap (M := MatTensor.obj Q ((entryFunctor F).obj M) ((entryFunctor F).obj N))
      (N := (entryFunctor F).obj (MatTensor.obj P M N)) (Equiv.refl (M.ι × N.ι))
      (fun i => (K.μ (M.X i.1) (N.X i.2)).hom) := rfl

theorem Comparison.sum_natural {M N M' N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    (K.sumIso M N).hom ≫ (entryFunctor F).map (MatTensor.map P f g) =
      MatTensor.map Q ((entryFunctor F).map f) ((entryFunctor F).map g) ≫ (K.sumIso M' N').hom := by
  rw [sumIso_hom, sumIso_hom]
  apply permute_naturality
  intro i j
  exact K.natural (f i.1 j.1) (g i.2 j.2)

include hQ in
theorem Comparison.sum_assoc (U V W : Mat_ C) :
    MatTensor.map Q (K.sumIso U V).hom (𝟙 ((entryFunctor F).obj W)) ≫
      (K.sumIso (MatTensor.obj P U V) W).hom ≫ (entryFunctor F).map (associator P U V W).hom =
    (associator Q ((entryFunctor F).obj U) ((entryFunctor F).obj V) ((entryFunctor F).obj W)).hom ≫
      MatTensor.map Q (𝟙 ((entryFunctor F).obj U)) (K.sumIso V W).hom ≫
      (K.sumIso U (MatTensor.obj P V W)).hom := by
  simp only [sumIso_hom, associator_hom, entryFunctor_permute, ← permute_id ((entryFunctor F).obj W),
    ← permute_id ((entryFunctor F).obj U), map_permute Q hQ, permute_comp]
  apply permute_ext
  intro i
  exact K.assoc (U.X i.1.1) (V.X i.1.2) (W.X i.2)

/-- The same strong comparison on arbitrary finite sums, with naturality for
every matrix and associativity proved on every summand. -/
noncomputable def Comparison.onSums :
    (P.onSums hP).Comparison (Q.onSums hQ) (entryFunctor F) where
  μ := K.sumIso
  natural := K.sum_natural
  assoc := K.sum_assoc hQ

/-- A strong semigroupal equivalence passes to the additive completions. -/
noncomputable def Equivalence.onSums (E : P.Equivalence Q) [E.underlying.functor.Additive] :
    (P.onSums hP).Equivalence (Q.onSums hQ) where
  underlying := (entryFunctor E.underlying.functor).asEquivalence
  comparison := E.comparison.onSums hP hQ

end TYSemigroups.Semigroupal
