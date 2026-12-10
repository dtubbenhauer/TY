import TYSemigroups.EmbeddedLocalCoherence

/-! # The faithful additive retraction of Proposition 5A.2

Relabel every entry of a matrix of diagrams. Juxtaposition preserves the
ordered pair of copy indices. Its tensor comparison only identifies two
equal labelled boundary words. No injectivity assumption on the ambient
label map is needed.
-/

open CategoryTheory
namespace TYSemigroups.Diagram.IdealRelabelling
universe u
variable {A S T : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Semigroup T]
    [Fintype A] [Fintype T] [Field k] {I : GroupIdeal A S} {J : GroupIdeal A T}
    (L : IdealRelabelling I J) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D₀" => globalRelations I χ τ
local notation "D" => globalRelations J χ τ
local notation "F" => L.functor χ τ hτ

instance relabelSums_faithful [Fintype S] : (F).mapMat_.Faithful where
  map_injective {X Y f g} h := by
    apply Mat_.hom_ext
    intro i j
    apply (F).map_injective
    exact congrFun (congrFun h i) j

noncomputable def sumsTensorIso (M N : Mat_ (Object D₀)) :
    sumTensorObj D ((F).mapMat_.obj M) ((F).mapMat_.obj N) ≅
      (F).mapMat_.obj (sumTensorObj D₀ M N) :=
  permuteIso (Equiv.refl (M.ι × N.ι)) (fun i =>
    eqToIso (congrArg (Object.mk (R := D))
      (L.append (M.X i.1).word (N.X i.2).word).symm))

omit [Fintype T] in
private theorem relabelConjugate {U V X Y : Word T} (hx : U=X) (hy : V=Y) (f : Hom D U V) :
    eqToHom (congrArg (Object.mk (R := D)) hx) ≫ (castQ hx hy f : Object.mk X ⟶ Object.mk Y) =
    (f : Object.mk U ⟶ Object.mk V) ≫ eqToHom (congrArg (Object.mk (R := D)) hy) := by
  subst X Y
  simp [castQ]

theorem sumsTensorIso_natural {M N P Q : Mat_ (Object D₀)}
    (f : M ⟶ P) (g : N ⟶ Q) :
    (sumsTensorIso L χ hτ M N).hom ≫ (F).mapMat_.map (sumTensorMap D₀ f g) =
    sumTensorMap D ((F).mapMat_.map f) ((F).mapMat_.map g) ≫ (sumsTensorIso L χ hτ P Q).hom := by
  apply permute_naturality
  intro i j
  have h := L.map_tensor χ τ hτ (f i.1 j.1) (g i.2 j.2)
  let hx := (L.append (M.X i.1).word (N.X i.2).word).symm
  let hy := (L.append (P.X j.1).word (Q.X j.2).word).symm
  change eqToHom (congrArg (Object.mk (R:=D)) hx) ≫ (L.mapHom χ τ hτ _ _ (tensorQ D₀ (f i.1 j.1) (g i.2 j.2)) : Object.mk (R:=D) _ ⟶ Object.mk _) =
    (_ : Object.mk (R:=D) _ ⟶ Object.mk _) ≫ eqToHom (congrArg (Object.mk (R:=D)) hy)
  rw [h]
  exact relabelConjugate (J := J) χ _ _ _

private theorem relabelFunctor_map_relabel {C B : Type*} [Category C] [Category B] [Preadditive C] [Preadditive B]
    (G : C ⥤ B) [G.Additive] {M N : Mat_ C} (e : M.ι ≃ N.ι) (h : ∀ i, M.X i = N.X (e i)) :
    G.mapMat_.map (relabel e h) =
      relabel (M := G.mapMat_.obj M) (N := G.mapMat_.obj N) e (fun i => congrArg G.obj (h i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  change G.map (relabel e h i j) = _
  by_cases he : e i = j
  · subst j
    simp [relabel, permuteMap, eqToHom_map]
  · simp [relabel, permuteMap, he]

private theorem sumsTensorIso_relabel (M N : DiagramSum D₀) :
    (sumsTensorIso L χ hτ M N).hom = relabel
      (M := sumTensorObj D ((F).mapMat_.obj M) ((F).mapMat_.obj N))
      (N := (F).mapMat_.obj (sumTensorObj D₀ M N)) (Equiv.refl (M.ι × N.ι))
      (fun i => congrArg (Object.mk (R := D)) (L.append (M.X i.1).word (N.X i.2).word).symm) := rfl

noncomputable def sumsSemigroupal :
    (additiveSemigroupal D₀).Comparison (additiveSemigroupal D) (F).mapMat_ where
  μ := sumsTensorIso L χ hτ
  natural := sumsTensorIso_natural L χ hτ
  assoc U V W := by
    change sumTensorMap D _ _ ≫ _ ≫ (F).mapMat_.map (sumAssociator D₀ U V W).hom =
      (sumAssociator D _ _ _).hom ≫ sumTensorMap D _ _ ≫ _
    simp only [sumsTensorIso_relabel, sumAssociator_relabel, relabelFunctor_map_relabel,
      ← relabel_id ((F).mapMat_.obj W), ← relabel_id ((F).mapMat_.obj U), sumTensor_relabel, relabel_comp]
    rfl


/-- The faithful strong semigroupal functor of 5A.2 on positive diagram sums.
On black labels it is the ideal retraction, and on red labels it is identity. -/
noncomputable abbrev retractionComparison (I : GroupIdeal A S) :=
  (retractIdeal I).sumsSemigroupal χ hτ

section Retraction
variable (K : GroupIdeal A S) [Fintype S]
local notation "Dₗ" => globalRelations (GroupIdeal.whole A) χ τ
local notation "inc" => functor (includeIdeal K) χ τ hτ
local notation "ret" => functor (retractIdeal K) χ τ hτ

omit [Fintype A] [Fintype S] in
theorem retraction_word (U : Word A) :
    (retractIdeal K).word ((includeIdeal K).word U) = U := by
  have l (a : Option A) : (retractIdeal K).lbl ((includeIdeal K).lbl a) = a := by
    cases a <;> simp [lbl, retractIdeal, includeIdeal, K.retraction_incl]
  obtain ⟨a,as⟩ := U
  simp only [word, List.map_map, l]
  rw [show (retractIdeal K).lbl ∘ (includeIdeal K).lbl = id from funext l, List.map_id_fun]
  rfl

private theorem recastEval {U V X Y : Word A} (hu : U=X) (hv : V=Y) (f : Hom Dₗ U V) :
    regularEvaluation (GroupIdeal.whole A) χ τ hτ _ _ (castQ hu hv f) =
      PathTensor.castHom (congrArg (localWord _) hu) (congrArg (localWord _) hv)
        (regularEvaluation (GroupIdeal.whole A) χ τ hτ _ _ f) := by
  cases hu; cases hv; rfl

omit [Fintype A] [Field k] in
private theorem recastTwice {a b c d e f : List (Option A)}
    (ha : a = c) (hb : b = d) (hc : c = e) (hd : d = f) (u : PathTensor.Hom k a b) :
    PathTensor.castHom hc hd (PathTensor.castHom ha hb u) =
      PathTensor.castHom (ha.trans hc) (hb.trans hd) u := by
  cases ha; cases hb; cases hc; cases hd; rfl

/-- Inclusion followed by retraction fixes every local coupon, including its
matrix entries and interior fusion vertices. -/
theorem retraction_localCoupon {U V : Word A} (f : Hom Dₗ U V) :
    castQ (retraction_word K U) (retraction_word K V)
      ((retractIdeal K).mapHom χ τ hτ _ _ ((includeIdeal K).mapHom χ τ hτ _ _ f)) = f := by
  apply regularEvaluation_injective (GroupIdeal.whole A) χ τ hτ
  rw [recastEval, map_path, map_path, recastTwice, recastTwice]
  rfl

private theorem eqOfCast {U V X Y : Word A} (hx : U=X) (hy : V=Y)
    (f : Hom Dₗ U V) (g : Hom Dₗ X Y) (h : castQ hx hy f = g) :
    (f : Object.mk U ⟶ _) ≫ eqToHom (congrArg (Object.mk (R:=Dₗ)) hy) =
      eqToHom (congrArg (Object.mk (R:=Dₗ)) hx) ≫ g := by
  cases hx; cases hy; simpa [castQ] using h

/-- The copy-index-preserving natural isomorphism from restriction of the
retraction to the identity of the entire local additive category. -/
noncomputable def retraction_localIso : (inc).mapMat_ ⋙ (ret).mapMat_ ≅ 𝟭 (Mat_ (Object Dₗ)) :=
  NatIso.ofComponents (fun M => permuteIso (Equiv.refl M.ι)
    (fun i => eqToIso (congrArg (Object.mk (R:=Dₗ)) (retraction_word K (M.X i).word)))) (by
    intro M N f
    symm
    apply permute_naturality
    intro i j
    exact (eqOfCast χ _ _ _ _ (retraction_localCoupon χ hτ K (f i j))).symm)

private theorem retractionIso_entry (M : Mat_ (Object Dₗ)) :
    (retraction_localIso χ hτ K).hom.app M = relabel
      (M := ((inc).mapMat_ ⋙ (ret).mapMat_).obj M) (N := M)
      (Equiv.refl M.ι) (fun i => congrArg (Object.mk (R:=Dₗ)) (retraction_word K (M.X i).word)) := rfl

/-- On local sums the identification with the identity is a tensor
identification, including arbitrary multiplicities. -/
theorem retraction_localIso_tensor (M N : Mat_ (Object Dₗ)) :
    ((((includeIdeal K).sumsSemigroupal χ hτ).comp
       ((retractIdeal K).sumsSemigroupal χ hτ)).μ M N).hom ≫
      (retraction_localIso χ hτ K).hom.app (sumTensorObj Dₗ M N) =
    sumTensorMap Dₗ ((retraction_localIso χ hτ K).hom.app M) ((retraction_localIso χ hτ K).hom.app N) := by
  change ((sumsTensorIso (retractIdeal K) χ hτ _ _).hom ≫
    (ret).mapMat_.map (sumsTensorIso (includeIdeal K) χ hτ M N).hom) ≫ _ = _
  simp only [retractionIso_entry, sumsTensorIso_relabel, relabelFunctor_map_relabel, sumTensor_relabel, relabel_comp]
  rfl

end Retraction
end TYSemigroups.Diagram.IdealRelabelling
