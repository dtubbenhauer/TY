import TYSemigroups.Multiplicity
import TYSemigroups.Translations
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

/-!
# Reassociation, simple multiplicities, and the full channel rule

A bilinear tensor product is used as a bifunctor additive in each variable.
No tensor unit or global associator is needed. The only reassociations used
are the isomorphisms at the two triples in Theorem 3B.2.

The copies of a simple object labelled by `x` are indexed by `Fin (n x)`.
The multiplicity equations are conclusions: they come from applying
`Hom(B t, -)` and taking dimension over the ground field.
-/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace TYSemigroups

variable {S : Type*} [Fintype S] [Semigroup S]
variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]

/-- Index the `n x` copies of each black label `x` in the red square. -/
abbrev Copies {S : Type*} (n : S → ℕ) := Σ x, Fin (n x)

/-- The fusion rules and the two invertible reassociations used in (3C.3). -/
structure ChannelData (S : Type*) [Fintype S] [Semigroup S]
    (C : Type*) [Category C] [Preadditive C] [HasFiniteBiproducts C] (n : S → ℕ) where
  black : S → C
  simple (x : S) : Simple (black x)
  labels {x y : S} : (black x ≅ black y) → x = y
  red : C
  tensor : C ⥤ C ⥤ C
  additiveLeft (x : C) : (tensor.obj x).Additive
  additiveRight (x : C) : (tensor.flip.obj x).Additive
  blackBlack (s x : S) : (tensor.obj (black s)).obj (black x) ≅ black (s * x)
  blackRed (s : S) : (tensor.obj (black s)).obj red ≅ red
  redBlack (s : S) : (tensor.obj red).obj (black s) ≅ red
  redRed : (tensor.obj red).obj red ≅ ⨁ fun p : Copies n => black p.1
  smm (s : S) : (tensor.obj ((tensor.obj (black s)).obj red)).obj red ≅
    (tensor.obj (black s)).obj ((tensor.obj red).obj red)
  mms (s : S) : (tensor.obj ((tensor.obj red).obj red)).obj (black s) ≅
    (tensor.obj red).obj ((tensor.obj red).obj (black s))

/-- An additive functor preserves a finite biproduct in any indexing universe. -/
private noncomputable def mapSumIso {J : Type*} [Fintype J] (F : C ⥤ C)
    [F.Additive] (X : J → C) : F.obj (⨁ X) ≅ ⨁ fun j => F.obj (X j) := by
  let e := Fintype.equivFin J
  let X' : Fin (Fintype.card J) → C := fun i => X (e.symm i)
  have w (j : J) : X' (e j) ≅ X j := eqToIso (by simp [X'])
  exact F.mapIso (biproduct.whiskerEquiv e w) ≪≫ F.mapBiproduct X' ≪≫
    (biproduct.whiskerEquiv (f := fun j => F.obj (X j)) (g := F.obj ∘ X') e
      (fun j => F.mapIso (w j))).symm

namespace ChannelData

variable {n : S → ℕ} (D : ChannelData S C n)

/-- Expanding the two bracketings of `smm` reindexes the black labels by left translation. -/
noncomputable def leftSumIso (s : S) :
    (⨁ fun p : Copies n => D.black p.1) ≅ ⨁ fun p : Copies n => D.black (s * p.1) := by
  let F := D.tensor.obj (D.black s)
  letI : F.Additive := D.additiveLeft _
  exact D.redRed.symm ≪≫ (D.tensor.flip.obj D.red).mapIso (D.blackRed s).symm ≪≫
    D.smm s ≪≫ F.mapIso D.redRed ≪≫ mapSumIso F _ ≪≫
    biproduct.mapIso (fun p : Copies n => D.blackBlack s p.1)

/-- Expanding the two bracketings of `mms` reindexes the black labels by right translation. -/
noncomputable def rightSumIso (s : S) :
    (⨁ fun p : Copies n => D.black p.1) ≅ ⨁ fun p : Copies n => D.black (p.1 * s) := by
  let F := D.tensor.flip.obj (D.black s)
  letI : F.Additive := D.additiveRight _
  exact D.redRed.symm ≪≫ (D.tensor.obj D.red).mapIso (D.redBlack s).symm ≪≫
    (D.mms s).symm ≪≫ F.mapIso D.redRed ≪≫ mapSumIso F _ ≪≫
    biproduct.mapIso (fun p : Copies n => D.blackBlack p.1 s)

end ChannelData

variable (k : Type*) [Field k] [Linear k C]

/-- The projections onto the summands give linear coordinates on maps into a biproduct. -/
noncomputable def homBiproductEquiv {J : Type*} [Finite J] (T : C) (X : J → C) :
    (T ⟶ ⨁ X) ≃ₗ[k] ((j : J) → (T ⟶ X j)) where
  toFun g j := g ≫ biproduct.π X j
  invFun := biproduct.lift
  left_inv g := by apply biproduct.hom_ext; intro j; simp
  right_inv v := by funext j; simp
  map_add' f g := by funext j; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r g := by funext j; exact Linear.smul_comp _ _ _ _ _ _

variable [HasKernels C] [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

namespace ChannelData

variable {n : S → ℕ} (D : ChannelData S C n)

/-- The `t`-multiplicity of a direct sum of translated labels is its weighted fiber size. -/
theorem finrank_hom_sum (f : S → S) (t : S) :
    Module.finrank k (D.black t ⟶ ⨁ fun p : Copies n => D.black (f p.1)) = fiberMass f n t := by
  classical
  haveI (x : S) : Simple (D.black x) := D.simple x
  rw [(homBiproductEquiv k (D.black t) (fun p : Copies n => D.black (f p.1))).finrank_eq,
    Module.finrank_pi_fintype, Fintype.sum_sigma]
  unfold fiberMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : f x = t
  · subst t
    simp [finrank_endomorphism_simple_eq_one k]
  · have hz := finrank_hom_simple_simple_eq_zero_of_not_iso k
        (X := D.black t) (Y := D.black (f x)) (fun i => h (D.labels i).symm)
    simp [h, hz]

include k D

/-- Applying `Hom(black t, -)` to an isomorphism of the two expansions preserves multiplicity. -/
theorem multiplicity_of_sumIso (f : S → S)
    (i : (⨁ fun p : Copies n => D.black p.1) ≅ ⨁ fun p : Copies n => D.black (f p.1)) (t : S) :
    n t = fiberMass f n t := by
  classical
  calc
    n t = fiberMass id n t :=
      (fiberMass_eq_of_unique_positive rfl (fun _ h _ => h)).symm
    _ = Module.finrank k (D.black t ⟶ ⨁ fun p : Copies n => D.black p.1) :=
      (D.finrank_hom_sum k id t).symm
    _ = Module.finrank k (D.black t ⟶ ⨁ fun p : Copies n => D.black (f p.1)) :=
      (Linear.homCongr k (Iso.refl _) i).finrank_eq
    _ = fiberMass f n t := D.finrank_hom_sum k f t

/-- Equation (3C.3) follows from categorical fusion and invertible reassociation. -/
theorem multiplicityEquations : MultiplicityEquations n where
  left s := D.multiplicity_of_sumIso k (s * ·) (D.leftSumIso s)
  right s := D.multiplicity_of_sumIso k (· * s) (D.rightSumIso s)

end ChannelData

omit [Semigroup S] in
/-- In the full channel rule every label occurs, so a positive fiber over each target
makes a translation surjective. Finiteness then makes it bijective. -/
theorem bijective_of_unit_fiberMass (f : S → S)
    (h : ∀ t, 1 = fiberMass f (fun _ => 1) t) : Function.Bijective f := by
  apply Finite.surjective_iff_bijective.mp
  intro t
  have hp : 0 < fiberMass f (fun _ => 1) t := (h t) ▸ Nat.zero_lt_one
  obtain ⟨x, hx, _⟩ := fiberMass_pos_iff.mp hp
  exact ⟨x, hx⟩

include k in
/-- The two translations are bijections for the categorical full channel rule. -/
theorem ChannelData.translations_bijective (D : ChannelData S C (fun _ => 1)) (s : S) :
    Function.Bijective (fun x => s * x) ∧ Function.Bijective (fun x => x * s) :=
  let e := D.multiplicityEquations k
  ⟨bijective_of_unit_fiberMass _ (e.left s), bijective_of_unit_fiberMass _ (e.right s)⟩

include k in
/-- Theorem 3B.2: the full channel rule forces a group with the original multiplication. -/
noncomputable def ChannelData.groupOfFullChannels [Nonempty S] (D : ChannelData S C (fun _ => 1)) :
    Group S :=
  groupOfBijectiveTranslations (fun s => (D.translations_bijective k s).1)
    (fun s => (D.translations_bijective k s).2)

include k in
/-- The group recovered by Theorem 3B.2 has precisely the given product on labels. -/
theorem ChannelData.groupOfFullChannels_mul [Nonempty S] (D : ChannelData S C (fun _ => 1))
    (s t : S) : (D.groupOfFullChannels k).mul s t = s * t := rfl

end TYSemigroups
