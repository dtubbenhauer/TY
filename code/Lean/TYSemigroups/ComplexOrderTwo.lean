import TYSemigroups.ComplexOrderTwoData
import TYSemigroups.OrderTwoTemperleyLieb

/-! Proposition 7C.4 for the complex order-two bicharacter. The loop
parameter is supplied as either root of δ² = 2. The ambient semigroup
can be any finite semigroup containing this two-element group as an ideal. -/

namespace TYSemigroups.ComplexOrderTwo

open TemperleyLieb Diagram Diagram.RedSites

/-- The nontrivial label has bicharacter value -1 at itself. -/
def data : OrderTwoData bicharacter := ⟨g, g_ne_one, cases_eq, value_g_g⟩

variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S)

/-- The actual diagram endomorphisms for the choice τ = δ⁻¹. -/
abbrev EndPower (δ : ℂ) (n : ℕ) (hn : 2 ≤ n) :=
  CategoryTheory.End (Object.mk (R := globalRelations I bicharacter δ⁻¹) (Word.redPower n (by omega)))

variable {δ : ℂ} (hδ : δ ^ 2 = 2) (n : ℕ) (hn : 2 ≤ n)

private def reindex {P : ℂ → Type*} {a b : ℂ} (h : a = b) (f : P a) : P b := h ▸ f

/-- The representation of Proposition 7C.1 at τ = δ⁻¹. The equality
(δ⁻¹)⁻¹ = δ identifies its source with the usual TL algebra at δ. -/
noncomputable def representation : TL δ n →ₐ[ℂ] EndPower I δ n hn :=
  reindex (P := fun a => TL a n →ₐ[ℂ] EndPower I δ n hn) (inv_inv δ)
    (powerTemperleyLiebRepresentation I bicharacter (normalization hδ) n hn)

/-- The order-two complex quotient presentation, with δ itself as parameter. -/
noncomputable def quotientEquiv : OrderTwoQuotient δ n ≃ₐ[ℂ] EndPower I δ n hn :=
  reindex (P := fun a => OrderTwoQuotient a n ≃ₐ[ℂ] EndPower I δ n hn) (inv_inv δ)
    (orderTwoTemperleyLiebEquiv I bicharacter data (normalization hδ) n hn)

private theorem comp_reindex {B : Type*} [Ring B] [Algebra ℂ B] {a b : ℂ} (h : a = b)
    (e : OrderTwoQuotient a n ≃ₐ[ℂ] B) (f : TL a n →ₐ[ℂ] B)
    (hf : e.toAlgHom.comp (orderTwoQuotientMap a n) = f) :
    (reindex (P := fun d => OrderTwoQuotient d n ≃ₐ[ℂ] B) h e).toAlgHom.comp
        (orderTwoQuotientMap b n) = reindex (P := fun d => TL d n →ₐ[ℂ] B) h f := by
  cases h
  exact hf

/-- The quotient factorization is the existing diagram representation. -/
theorem quotientEquiv_comp_quotientMap :
    (quotientEquiv I hδ n hn).toAlgHom.comp (orderTwoQuotientMap δ n) = representation I hδ n hn :=
  comp_reindex n (inv_inv δ) _ _
    (orderTwoTemperleyLiebEquiv_comp_quotientMap I bicharacter data (normalization hδ) n hn)

theorem representation_surjective : Function.Surjective (representation I hδ n hn) := by
  rw [← quotientEquiv_comp_quotientMap]
  exact (quotientEquiv I hδ n hn).surjective.comp (orderTwoQuotientMap_surjective δ n)

theorem representation_ker : TwoSidedIdeal.ker (representation I hδ n hn) = orderTwoIdeal δ n := by
  ext x
  rw [TwoSidedIdeal.mem_ker, ← orderTwoQuotientMap_eq_zero_iff, ← quotientEquiv_comp_quotientMap]
  exact map_eq_zero_iff _ (quotientEquiv I hδ n hn).injective

/-- Test an arbitrary complex Temperley–Lieb expression against the generated
two-sided ideal before applying it as a diagram. -/
theorem representation_eq_zero_iff (x : TL δ n) :
    representation I hδ n hn x = 0 ↔ x ∈ orderTwoIdeal δ n := by
  rw [← representation_ker I hδ n hn, TwoSidedIdeal.mem_ker]

private theorem reindex_generator {B : Type*} [Ring B] [Algebra ℂ B] {a b : ℂ}
    (h : a = b) (f : TL a n →ₐ[ℂ] B) (i : Fin (n-1)) :
    (reindex (P := fun d => TL d n →ₐ[ℂ] B) h f) (generator b i) = f (generator a i) := by
  cases h
  rfl

omit [Fintype S] in
/-- The image of the i-th generator is the scaled unit-channel projector
in the given ambient diagram quotient. -/
@[simp] theorem representation_generator (i : Fin (n-1)) :
    representation I hδ n hn (generator δ i) =
      δ • eOnPower (globalRelations I bicharacter δ⁻¹) n hn i 1 := by
  unfold representation
  rw [reindex_generator, powerTemperleyLiebRepresentation_generator, inv_inv]

include hδ in
theorem finrank_end : Module.finrank ℂ (EndPower I δ n hn) = 2 ^ (n - 1) :=
  orderTwo_finrank I bicharacter data (normalization hδ) n hn

end TYSemigroups.ComplexOrderTwo
