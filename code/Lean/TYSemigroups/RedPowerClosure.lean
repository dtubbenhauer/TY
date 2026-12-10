import TYSemigroups.RedPowerTrace

/-! The scalar trace of a red power is the genuine ambient local closure of
the given coupon. Relabelling a red coupon by the retraction and the inclusion
returns the same diagram, including when its interior uses ambient labels. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.RedPowerTrace
open ErasedWord IdealRelabelling RedSites

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S]
    [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hτ.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "K" => Mat_.embedding (Diagram.Object D)
local notation "F" => includeCoupon χ (τ := τ)
local notation "G" => functor (includeIdeal I) χ τ H
local notation "Ret" => functor (retractIdeal I) χ τ H
local notation "Z" => sumInclusion I χ H
local notation "B" => closureBoundary I χ (τ := τ)
noncomputable local instance ambientPowerMon : MonoidalCategory C := additiveMonoidalCategory J χ H

omit [Fintype A] [Fintype S] in
private theorem fixedWord {n : ℕ} (p : 0 < n) :
    (includeIdeal I).word ((retractIdeal I).word (Word.redPower n p)) = Word.redPower n p := by
  simp [IdealRelabelling.word, Word.redPower, IdealRelabelling.lbl]

omit [Fintype S] in
private theorem evalCast {U V : Word S} (h : U=V) (f : EndWord D U) :
    regularEvaluation I χ τ H _ _ (castQ h h f) =
    PathTensor.castHom (congrArg (localWord I) h) (congrArg (localWord I) h)
      (regularEvaluation I χ τ H _ _ f) := by cases h; rfl

private theorem composeCast {A k : Type*} [CommGroup A] [Field k]
    {a b c : List (Option A)} (h : a=b) (h' : b=c) (f : PathTensor.Hom k a a) :
    PathTensor.castHom h' h' (PathTensor.castHom h h f) =
      PathTensor.castHom (h.trans h') (h.trans h') f := by cases h; cases h'; rfl

/-- On red powers the inclusion recovers the original ambient coupon;
the proof uses faithful evaluation only to compare the two relabellings. -/
theorem recover_redCoupon (n : ℕ) (p : 0 < n) (f : EndWord D (Word.redPower n p)) :
    castQ (fixedWord I p) (fixedWord I p)
      ((includeIdeal I).mapHom χ τ H _ _ ((retractIdeal I).mapHom χ τ H _ _ f)) = f := by
  apply regularEvaluation_injective I χ τ H
  rw [evalCast, IdealRelabelling.map_path, IdealRelabelling.map_path, composeCast, composeCast]
  rfl

private def positiveWord (n : ℕ) (p : 0 < n) : Diagram.Object D := ⟨Word.redPower n p⟩

/-- Identify the included local representative with the literal singleton
sum on the positive red-power boundary in the ambient presentation. -/
noncomputable def ambientPowerIso (n : ℕ) (p : 0 < n) :
    (Z).obj ((F).obj ((Ret).obj (positiveWord I χ (τ := τ) n p))) ≅
      (K).obj (positiveWord I χ (τ := τ) n p) :=
  (K).mapIso ((G).mapIso ((positiveEquivalence D₀).counitIso.app _) ≪≫
    eqToIso (congrArg (Diagram.Object.mk (R := D)) (fixedWord I p)))

omit [Fintype S] hτ in
private theorem eq_natural {U V : Word S} (h : U = V) (f : EndWord D U) (g : EndWord D V)
    (hg : castQ h h f = g) :
    (f : Diagram.Object.mk U ⟶ _) ≫ eqToHom (congrArg (Diagram.Object.mk (R := D)) h) =
      eqToHom (congrArg (Diagram.Object.mk (R := D)) h) ≫ g := by cases h; simpa [castQ] using hg

/-- The boundary comparison intertwines the included local diagram with the
original ambient endomorphism, before taking either trace. -/
theorem ambientPowerIso_natural (n : ℕ) (p : 0 < n) (f : EndWord D (Word.redPower n p)) :
    (Z).map ((F).map ((Ret).map (X := positiveWord I χ n p) (Y := positiveWord I χ n p) f)) ≫
      (ambientPowerIso I χ n p).hom =
      (ambientPowerIso I χ n p).hom ≫ (K).map (X := positiveWord I χ n p) (Y := positiveWord I χ n p) f := by
  let X := positiveWord I χ (τ := τ) n p
  let g := (Ret).map (X := X) (Y := X) f
  let E := positiveEquivalence D₀
  let e := E.counitIso.app ((Ret).obj X)
  let h := congrArg (Diagram.Object.mk (R := D)) (fixedWord I p)
  have he : (E.inverse ⋙ E.functor).map g ≫ e.hom = e.hom ≫ g := E.counitIso.hom.naturality g
  have hi : (G).map g ≫ eqToHom h = eqToHom h ≫ f := eq_natural I χ _ _ f (recover_redCoupon I χ n p f)
  change (K).map ((G).map ((E.inverse ⋙ E.functor).map g)) ≫ (K).map ((G).map e.hom ≫ eqToHom h) =
    (K).map ((G).map e.hom ≫ eqToHom h) ≫ (K).map f
  rw [← (K).map_comp, ← (K).map_comp, ← Category.assoc, ← (G).map_comp, he, (G).map_comp]
  simp only [Category.assoc, hi]

/-- Closing the given ambient coupon on its local representative lands in
the endomorphisms of the ideal identity strand. -/
noncomputable def ambientClosure (ρ : Pivotal.Sign k) (n : ℕ) (p : 0 < n)
    (f : EndWord D (Word.redPower n p)) : B ⟶ B :=
  let X := positiveWord I χ (τ := τ) n p
  let e := ambientPowerIso I χ (τ := τ) n p
  idealRightTrace I χ ρ (X := (Z).toEssImage.obj ((F).obj ((Ret).obj X)))
    (e.hom ≫ (K).map (X := X) (Y := X) f ≫ e.inv)

/-- The scalar used in the normalization is the scalar of the existing
categorical closure in End(e), for every ambient diagram on red strands. -/
theorem ambientClosure_eq_scalar (ρ : Pivotal.Sign k) (n : ℕ) (p : 0 < n)
    (f : EndWord D (Word.redPower n p)) :
    ambientClosure I χ ρ n p f = scalar I χ ρ _ f • 𝟙 B := by
  let X := positiveWord I χ (τ := τ) n p
  let e := ambientPowerIso I χ (τ := τ) n p
  let g := (Ret).map (X := X) (Y := X) f
  have he : e.hom ≫ (K).map (X := X) (Y := X) f ≫ e.inv = (Z).map ((F).map g) := by
    rw [← Category.assoc, ← ambientPowerIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold ambientClosure
  change idealRightTrace I χ ρ (X := (Z).toEssImage.obj ((F).obj ((Ret).obj X))) _ = _
  rw [he, idealRightTrace_map, localScalar_spec χ ρ ((Ret).obj X).word g]
  let c := scalar I χ ρ _ f
  change (Z).map (c • 𝟙 (𝟙_ C)) = c • 𝟙 B
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  change (G).map (c • (𝟙 (𝟙_ C)) PUnit.unit PUnit.unit) = c • (𝟙 B) PUnit.unit PUnit.unit
  rw [Mat_.id_apply_self, Mat_.id_apply_self]
  change (G).map (c • 𝟙 (pos D₀ (.one (some 1)))) = _
  rw [Functor.map_smul, (G).map_id]
  rfl

/-- Formula (7G.1) read directly in the ambient endomorphism algebra at e.
The scalar is independent of the selected group-labelled representative. -/
theorem normalized_ambientClosure (ρ : Pivotal.Sign k) (n : ℕ) (p : 0 < n)
    (f : EndWord D (Word.redPower n p)) :
    normalized I χ ρ n p f =
      RedCells.rootEndEquiv I χ τ H (some I.localUnit)
        (ambientClosure I χ ρ n p f PUnit.unit PUnit.unit) / (Pivotal.redDimension ρ τ)^n := by
  rw [normalized_apply, ambientClosure_eq_scalar]
  let c := scalar I χ ρ _ f
  change c / _ = RedCells.rootEndEquiv I χ τ H _ (c • (𝟙 B) PUnit.unit PUnit.unit) / _
  rw [Mat_.id_apply_self]
  change _ = RedCells.rootEndEquiv I χ τ H _ (c • 1) / _
  rw [map_smul, map_one, smul_eq_mul, mul_one]

end TYSemigroups.Diagram.RedPowerTrace
