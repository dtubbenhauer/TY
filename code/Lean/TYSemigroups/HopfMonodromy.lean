import TYSemigroups.CategoricalRedCurl

/-! Local monodromy in the additive diagram category, §8E. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Hopf
open Braiding ErasedWord ThreeRedTrees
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
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "hc" => commutative_of_braiding I χ H c
local notation "lc" => localRestrictionEquiv I χ hc c
local notation "p" => parametersOfDiagram I χ H c
local notation "w" => Coefficients.value J (normalCoefficients J χ p)

/-- First cross X over Y, then Y over X, using the actual restricted braiding. -/
noncomputable def monodromy (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  ((lc).braiding X Y).hom ≫ ((lc).braiding Y X).hom

/-- A single positive crossing on the reduced additive boundaries, evaluated
on the actual splitting vertex for its input channel. -/
theorem crossing_on_split (x y : Option A) (o : outputs J x y) :
    simpleFusionI J χ x y o ≫ ((lc).braiding (B x) (B y)).hom =
    ((w x y o.val) : k) • simpleFusionI J χ y x ⟨o.val, swapAllowed J mul_comm o.property⟩ := by
  let b := restrictionEquiv I χ H hc c
  have ha := exponent_two_of_braiding I χ H c
  have hp : parametersOfDiagram J χ H b = p := by
    change diagramBraidingEquiv J χ H mul_comm ha (restrictionEquiv I χ H hc c) =
      diagramBraidingEquiv I χ H hc ha c
    simp [restrictionEquiv, ha]
  have hs := crossing_split J χ H b mul_comm o.property
  rw [diagram_coefficients J χ H b mul_comm ha] at hs
  change compQ D₀ _ _ = ((normalCoefficients J χ (parametersOfDiagram J χ H b)).value J x y o.val : k) • _ at hs
  rw [hp] at hs
  let z : outputs J y x := ⟨o.val,swapAllowed J mul_comm o.property⟩
  let Q := eqToIso (congrArg (pos D₀) (rep_strand o.val))
  let X := pairingBoundary J χ (τ := τ) x y
  let Y := pairingBoundary J χ (τ := τ) y x
  let i : pos D₀ (.one o.val) ⟶ pos D₀ _ := ofRaw D₀ (.incl x y o)
  let l : pos D₀ (.one o.val) ⟶ pos D₀ _ := ofRaw D₀ (.incl y x z)
  let s : pos D₀ _ ⟶ pos D₀ _ := crossingAt J χ b x y
  have hs' : i ≫ s = (w x y o.val : k) • l := hs
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟨⟩,⟨⟩⟩
  simp only [Mat_.comp_apply]
  change (∑ j : PUnit × PUnit, _) = _
  rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit), Drinfeld.reduced_crossing_entry I χ c x y]
  simp only [simpleFusionI, Mat_.comp_apply]
  change (∑ j : PUnit, _) ≫ _ = (w x y o.val : k) • (∑ j : PUnit, _)
  rw [Fintype.sum_subsingleton _ PUnit.unit, Fintype.sum_subsingleton _ PUnit.unit]
  simp only [pairSingletonIso, permuteIso, permuteMap, dif_pos rfl, eqToHom_refl,
    Iso.refl_inv, Category.comp_id]
  split_ifs <;> try { exfalso; apply_assumption; rfl }
  change ((Q.hom ≫ i ≫ X.inv) ≫ 𝟙 _ ≫ 𝟙 _) ≫ X.hom ≫ s ≫ Y.inv =
    (w x y o.val : k) • ((Q.hom ≫ l ≫ Y.inv) ≫ 𝟙 _ ≫ 𝟙 _)
  simp only [Category.comp_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc i s, hs',
    Linear.smul_comp, Linear.comp_smul]

/-- Spectral action of the double crossing on each binary splitting. -/
theorem monodromy_on_split (x y : Option A) (o : outputs J x y) :
    simpleFusionI J χ x y o ≫ monodromy I χ c (B x) (B y) =
      ((w x y o.val : k) * (w y x o.val : k)) • simpleFusionI J χ x y o := by
  rw [monodromy, ← Category.assoc, crossing_on_split, Linear.smul_comp,
    crossing_on_split, smul_smul]

/-- Completeness of the fusion resolutions computes a map from its action on
each splitting. This is an equality of actual morphisms on the tensor of simples. -/
theorem monodromy_expansion (x y : Option A) :
    monodromy I χ c (B x) (B y) =
      ∑ o : outputs J x y, ((w x y o.val : k) * (w y x o.val : k)) •
        (simpleFusionP J χ x y o ≫ simpleFusionI J χ x y o) := by
  calc
    _ = (∑ o, simpleFusionP J χ x y o ≫ simpleFusionI J χ x y o) ≫ _ := by
      rw [simpleFusion_complete, Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp, Category.assoc, monodromy_on_split, Linear.comp_smul]

private theorem constant_spectrum (x y : Option A) (z : k)
    (hz : ∀ o : outputs J x y, (w x y o.val : k) * (w y x o.val : k) = z) :
    monodromy I χ c (B x) (B y) = z • 𝟙 _ := by
  rw [monodromy_expansion]
  simp_rw [hz]
  rw [← Finset.smul_sum, simpleFusion_complete]

omit [Fintype A] in
private theorem whole_retraction (a : A) : (J).retraction a = a := (J).retraction_incl a

/-- The black–black double crossing is the identity. -/
theorem black_black (a b : A) : monodromy I χ c (B (some a)) (B (some b)) = 𝟙 _ := by
  rw [← one_smul k (𝟙 _)]
  apply constant_spectrum
  intro _
  change χ.value ((J).retraction a) ((J).retraction b) * χ.value ((J).retraction b) ((J).retraction a) = 1
  rw [whole_retraction, whole_retraction, χ.value_symm b a, ← χ.value_mul_left,
    exponent_two_of_braiding I χ H c, χ.value_one_left]

private theorem mixed_coefficient (a : A) : ((p).q ((J).retraction a) : k) *
    ((p).q ((J).retraction a) : k) = χ.value a a := by
  rw [whole_retraction, ← pow_two]
  exact (Units.val_pow_eq_pow_val ..).symm.trans
    (congrArg Units.val ((p).toRefinement.q_sq (exponent_two_of_braiding I χ H c) a))

theorem black_red (a : A) :
    monodromy I χ c (B (some a)) (B none) = χ.value a a • 𝟙 _ :=
  constant_spectrum I χ c _ _ _ (fun _ => mixed_coefficient I χ c a)

theorem red_black (a : A) :
    monodromy I χ c (B none) (B (some a)) = χ.value a a • 𝟙 _ :=
  constant_spectrum I χ c _ _ _ (fun _ => mixed_coefficient I χ c a)

/-- The red double crossing resolves through the actual projection and
splitting on each channel, with the positive-crossing convention. -/
theorem red_red :
    monodromy I χ c (B none) (B none) = ((p).β : k)^2 •
      ∑ a : A, χ.value a a •
        (simpleFusionP J χ none none (redChannels a) ≫ simpleFusionI J χ none none (redChannels a)) := by
  rw [monodromy_expansion, ← (redChannels (I := J)).sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul]
  congr 1
  change (((p).β / (p).q ((J).retraction a) : kˣ) : k) *
    (((p).β / (p).q ((J).retraction a) : kˣ) : k) = _
  rw [Units.val_div_eq_div_val, ← pow_two, div_pow,
    show ((p).q ((J).retraction a) : k)^2 = χ.value a a by
      simpa only [pow_two] using mixed_coefficient I χ c a,
    div_eq_mul_inv, TYBicharacter.value_self_inverse (exponent_two_of_braiding I χ H c)]

end TYSemigroups.Diagram.Hopf
