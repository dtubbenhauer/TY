import TYSemigroups.BlackEvaluationJoin
import TYSemigroups.BlackPresentationLinear
import TYSemigroups.BlackGradedComparison

/-! # Evaluation of positive multiplication diagrams as a strong tensor functor

The tensorator changes the left comb on the concatenation to the two child
combs. The four-letter cocycle identity gives its coherence; both translations
are defined even at the first site of a nonunital semigroup. -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation
noncomputable section
universe u v
variable {S : Type u} {k : Type v} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

theorem Word.prod_join (u v : Word S) : (u.join v).prod = u.prod*v.prod := by
  rcases u with ⟨a,z⟩
  simpa [Word.prod, Word.join, List.foldl_append, Word.pre] using Word.prod_pre (z.foldl (· * ·) a) v

omit [Semigroup S] in
theorem Word.join_assoc (u v w : Word S) : (u.join v).join w = u.join (v.join w) := by
  cases u; cases v; cases w; simp [Word.join,List.append_assoc]

def singleTensor (U V : LinearWord S k) : LinearWord S k := ⟨U.word.join V.word⟩

def coefficient (U V : LinearWord S k) := Weighted.join ω U.word.prod V.word

def tensorComparison (U V : LinearWord S k) :
    BlackGraded.Line.tensor (U.line k) (V.line k) ≅ (singleTensor U V).line k :=
  BlackGraded.Line.unitIso (Word.prod_join U.word V.word).symm (coefficient ω U V)⁻¹

def tensorMap {U U' V V' : LinearWord S k} (f : U ⟶ U') (g : V ⟶ V') :
    singleTensor U V ⟶ singleTensor U' V' :=
  (lineHomEquiv k _ _).symm ((tensorComparison ω U V).inv ≫
    BlackGraded.Line.tensorMap ((evaluation k).map f) ((evaluation k).map g) ≫
    (tensorComparison ω U' V').hom)

theorem tensorMap_scalar {U U' V V' : LinearWord S k} (f : U ⟶ U') (g : V ⟶ V') :
    total k (tensorMap ω f g) = total k f * total k g * ((coefficient ω U V : k) / (coefficient ω U' V' : k)) := by
  have h := congrArg Subtype.val ((lineHomEquiv k _ _).apply_symm_apply
    ((tensorComparison ω U V).inv ≫ BlackGraded.Line.tensorMap ((evaluation k).map f) ((evaluation k).map g) ≫
    (tensorComparison ω U' V').hom))
  refine h.trans ?_
  change (((coefficient ω U V)⁻¹)⁻¹ : kˣ).val * ((total k f * total k g) * (((coefficient ω U' V')⁻¹ : kˣ) : k)) = _
  simp [div_eq_mul_inv]; ring

theorem total_eqToHom {U V : LinearWord S k} (h : U = V) : total k (eqToHom h) = 1 := by
  subst V; exact total_id k U

def tensorAssoc (U V W : LinearWord S k) :
    singleTensor (singleTensor U V) W ≅ singleTensor U (singleTensor V W) :=
  eqToIso (congrArg LinearWord.mk (Word.join_assoc U.word V.word W.word))

include hω in
private theorem coef_assoc (U V W : LinearWord S k) :
    coefficient ω U (singleTensor V W) * coefficient ω V W =
      ω U.word.prod V.word.prod W.word.prod * coefficient ω U V * coefficient ω (singleTensor U V) W := by
  simpa [coefficient,singleTensor,Word.prod_join] using Weighted.join_coherence ω hω U.word.prod V.word W.word

include hω in
private theorem scalar_nat {U U' V V' W W' : LinearWord S k} (f : U ⟶ U') (g : V ⟶ V') (h : W ⟶ W') :
    total k (tensorMap ω (tensorMap ω f g) h) = total k (tensorMap ω f (tensorMap ω g h)) := by
  simp only [tensorMap_scalar]
  by_cases fu : U.word.prod = U'.word.prod
  · by_cases gv : V.word.prod = V'.word.prod
    · by_cases hw : W.word.prod = W'.word.prod
      · have src := congrArg Units.val (coef_assoc ω hω U V W)
        have tgt := congrArg Units.val (coef_assoc ω hω U' V' W')
        simp only [Units.val_mul] at src tgt
        rw [fu, gv, hw] at src
        field_simp
        linear_combination (norm := ring) (total k f * total k g * total k h *
          (coefficient ω U V : k) * (coefficient ω (singleTensor U V) W : k)) * tgt -
          (total k f * total k g * total k h * (coefficient ω U' V' : k) *
          (coefficient ω (singleTensor U' V') W' : k)) * src
      · simp [total_eq_zero_of_ne k h hw]
    · simp [total_eq_zero_of_ne k g gv]
  · simp [total_eq_zero_of_ne k f fu]

include hω in
def wordSemigroupal : Semigroupal (LinearWord S k) where
  tensor := singleTensor
  tensorMap := tensorMap ω
  tensor_id U V := by apply total_injective k; simp [tensorMap_scalar,total_id]
  tensor_comp f g h j := by apply total_injective k; simp only [total_comp,tensorMap_scalar]; field_simp; ring
  assocIso := tensorAssoc
  assoc_natural f g h := by apply total_injective k; simpa [total_comp,tensorAssoc,total_eqToHom] using scalar_nat ω hω f g h
  pentagon U V W X := by
    apply total_injective k
    have one (u v w : LinearWord S k) : total k (tensorAssoc u v w).hom = 1 := total_eqToHom (k:=k) (congrArg LinearWord.mk (Word.join_assoc u.word v.word w.word))
    simp only [total_comp,tensorMap_scalar,total_id,one]
    simp [coefficient,singleTensor,Word.join_assoc,Word.prod_join,mul_assoc]

def wordComparison : (wordSemigroupal ω hω).Comparison (BlackGraded.Line.semigroupal ω hω) (evaluation k) where
  μ := tensorComparison ω
  natural {U V U' V'} f g := by
    apply Subtype.ext
    change ((coefficient ω U V)⁻¹ : kˣ).val * total k (tensorMap ω f g) =
      (total k f * total k g) * ((coefficient ω U' V')⁻¹ : kˣ).val
    rw [tensorMap_scalar]; field_simp
  assoc U V W := by
    apply Subtype.ext
    change (((coefficient ω U V)⁻¹ : kˣ).val * 1) * (((coefficient ω (singleTensor U V) W)⁻¹ : kˣ).val * total k (tensorAssoc U V W).hom) =
      (ω U.word.prod V.word.prod W.word.prod : k) * ((1 * ((coefficient ω V W)⁻¹ : kˣ).val) * ((coefficient ω U (singleTensor V W))⁻¹ : kˣ).val)
    simp [tensorAssoc,total_eqToHom]
    have h := congrArg Units.val (coef_assoc ω hω U V W)
    simp only [Units.val_mul] at h
    field_simp
    linear_combination (norm := ring) h

def wordEquivalence : (wordSemigroupal ω hω).Equivalence (BlackGraded.Line.semigroupal ω hω) :=
  ⟨(evaluation k).asEquivalence,wordComparison ω hω⟩

theorem tensor_biadditive : (wordSemigroupal ω hω).Biadditive where
  zero_left g := by apply total_injective k; change total k (tensorMap ω _ _) = _; simp [tensorMap_scalar]
  zero_right f := by apply total_injective k; change total k (tensorMap ω _ _) = _; simp [tensorMap_scalar]
  add_left f f' g := by apply total_injective k; change total k (tensorMap ω _ _) = _; simp [wordSemigroupal,tensorMap_scalar,add_mul]
  add_right f g g' := by apply total_injective k; change total k (tensorMap ω _ _) = _; simp [wordSemigroupal,tensorMap_scalar,mul_add,add_mul]

end
end TYSemigroups.BlackPresentation
