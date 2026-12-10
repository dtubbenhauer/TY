import TYSemigroups.ThreeRedEvaluation
import TYSemigroups.FixedComb

/-!
# The endomorphism algebra of three red strands
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype S] [Field k] [Fintype A] [DecidableEq A]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "EndRed" => Hom D (red (S := S)) red
local notation "EndThree" => Hom D (triple (S := S)) triple
local notation "B₃" => CategoryTheory.End (Object.mk (R := D) (triple (S := S)))

omit [DecidableEq A] in
/-- The only comb on a single red strand is the identity strand. -/
private theorem endRed_scalar_of_span (hs : (fixedComb D).pairSpan red red = ⊤) (f : EndRed) :
    ∃ c : k, c • ofRaw D (Raw.id red) = f := by
  apply Submodule.mem_span_singleton.mp
  have le : (fixedComb D).pairSpan red red ≤
      Submodule.span k {ofRaw D (Raw.id red)} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, a, b, rfl⟩
    change FusionProjection I (.of none) r at a b
    cases a
    cases b
    change compQ D (ofRaw D (Raw.id red)) (ofRaw D (Raw.id red)) ∈ _
    rw [compQ_id_left]
    exact Submodule.mem_span_singleton_self _
  apply le
  rw [hs]
  exact trivial

variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

omit [DecidableEq A] in
private theorem redScalar_injective (hs : (fixedComb D).pairSpan red red = ⊤) :
    Function.Injective (redScalar I χ hτ) := by
  intro f g h
  obtain ⟨x,rfl⟩ := endRed_scalar_of_span I χ hs f
  obtain ⟨y,rfl⟩ := endRed_scalar_of_span I χ hs g
  simp only [map_smul, redScalar_identity, smul_eq_mul, mul_one] at h
  rw [h]

/-- Faithfulness of the explicit three-red evaluation from the one-red
corner, using its reconstruction as a matrix over End(m). -/
private theorem evaluate_bijective_of_span (hs : (fixedComb D).pairSpan red red = ⊤) :
    Function.Bijective (evaluateMatrix I χ hτ) := by
  refine ⟨?_, evaluate_surjective I χ hτ⟩
  intro f g h
  apply (coordinateEquiv I χ).injective
  ext i j
  apply redScalar_injective I χ hτ hs
  exact congrFun (congrFun h i) j

/-- A normalized left tree pair reads as its elementary scalar matrix.
The endomorphism algebra uses multiplication in categorical order. -/
private noncomputable def endThreeEquiv_of_span (hs : (fixedComb D).pairSpan red red = ⊤) :
    B₃ ≃ₐ[k] Matrix A A k :=
  let ev : B₃ →ₗ[k] Matrix A A k := evaluateMatrix I χ hτ
  AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective ev (evaluate_bijective_of_span I χ hτ hs))
    (evaluate_identity I χ hτ) (fun f g => evaluate_comp I χ hτ g f)

omit [Fintype S] in
private theorem leftImage (a : A) :
    evaluateMatrix I χ hτ (leftProjector I χ a) = ThreeRed.leftProjector k a :=
  evaluate_matrixUnit I χ hτ a a

include hτ in
/-- The left projectors and the right projector at the ideal identity
generate the actual quotient endomorphism algebra. -/
private theorem generated_of_span (hs : (fixedComb D).pairSpan red red = ⊤) :
    Algebra.adjoin (A := B₃) k (Set.range (fun a : A => (leftProjector I χ (τ := τ) a : B₃)) ∪
      {(rightProjector I χ (τ := τ) 1 : B₃)}) = ⊤ := by
  let E := endThreeEquiv_of_span I χ hτ hs
  let B := Algebra.adjoin (A := B₃) k (Set.range (fun a : A => (leftProjector I χ (τ := τ) a : B₃)) ∪
    {(rightProjector I χ (τ := τ) 1 : B₃)})
  have hL (a : A) : (leftProjector I χ (τ := τ) a : B₃) ∈ B := Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩)
  have hR : (rightProjector I χ (τ := τ) 1 : B₃) ∈ B := Algebra.subset_adjoin (Or.inr rfl)
  have contains : Algebra.adjoin k (Set.range (ThreeRed.leftProjector (A := A) k) ∪
      {ThreeRed.rightProjector χ τ 1}) ≤ B.map E.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, rfl⟩ | hb)
    · exact ⟨_, hL a, leftImage I χ hτ a⟩
    · cases hb
      exact ⟨_, hR, evaluate_rightProjector I χ hτ 1⟩
  rw [ThreeRed.matrixAlgebra_generated χ hτ] at contains
  apply top_unique
  intro x _
  obtain ⟨y,hy,ey⟩ := contains (show E x ∈ (⊤ : Subalgebra k (Matrix A A k)) from trivial)
  exact E.injective ey ▸ hy

/-- Proposition 6A.4: endomorphisms in the presented diagram category form
the full matrix algebra on the left red-red channels. -/
noncomputable def endThreeEquiv : B₃ ≃ₐ[k] Matrix A A k :=
  endThreeEquiv_of_span I χ hτ (fixedComb_spans I χ hτ red red)

/-- Scalar coordinate (a,c) is the target row a and source column c. -/
theorem endThreeEquiv_matrixUnit (a c : A) :
    endThreeEquiv I χ hτ (matrixUnit I χ a c) = Matrix.stdBasisMatrix a c (1 : k) :=
  evaluate_matrixUnit I χ hτ a c

include hτ in
/-- The left projectors and just the right identity-channel projector already
generate every endomorphism of the three-red object. -/
theorem endThree_generated :
    Algebra.adjoin (A := B₃) k (Set.range (fun a : A => (leftProjector I χ (τ := τ) a : B₃)) ∪
      {(rightProjector I χ (τ := τ) 1 : B₃)}) = ⊤ :=
  generated_of_span I χ hτ (fixedComb_spans I χ hτ red red)

include hτ in
/-- The presented tree pairs span End(m³) without restricting the ambient
endomorphism to be a linear combination of particular input diagrams. -/
theorem matrixUnits_span :
    Submodule.span k (Set.range (fun p : A × A => matrixUnit I χ (τ := τ) p.1 p.2)) = ⊤ := by
  let E := endThreeEquiv I χ hτ
  let M := Submodule.span k (Set.range (fun p : A × A => matrixUnit I χ (τ := τ) p.1 p.2))
  have hM (B : Matrix A A k) : E.symm B ∈ M := by
    induction B using Matrix.induction_on' with
    | h_zero => exact (map_zero E.symm).symm ▸ M.zero_mem
    | h_add x y hx hy => rw [map_add]; exact M.add_mem hx hy
    | h_std_basis a c d =>
      have he : E.symm (Matrix.stdBasisMatrix a c (1 : k)) = matrixUnit I χ (τ := τ) a c :=
        E.symm_apply_eq.mpr (endThreeEquiv_matrixUnit I χ hτ a c).symm
      have sm : d • Matrix.stdBasisMatrix a c (1 : k) = Matrix.stdBasisMatrix a c d := by
        ext i j
        simp [Matrix.stdBasisMatrix, smul_ite]
      rw [← sm, map_smul, he]
      exact M.smul_mem d (Submodule.subset_span ⟨(a,c),rfl⟩)
  apply top_unique
  intro f _
  simpa only [AlgEquiv.symm_apply_apply] using hM (E f)

end TYSemigroups.Diagram.ThreeRedTrees
