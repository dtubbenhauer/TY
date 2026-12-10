import TYSemigroups.DiagramTensor
import TYSemigroups.ThreeRedSplitting

/-! # Recoupling inside planar contexts in the TY quotient -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} {χ : TYBicharacter A k} {τ : k}

section Recoupling

variable (I χ τ)
local notation "D" => globalRelations I χ τ
local notation "m" => Word.one (none : Option S)
local notation "mmm" => Word.append m (Word.append m m)

/-- Any one of the eight local equations remains true after filling a planar context. -/
theorem context_recoupling {U V X Y : Word S} (C : Context D U V X Y)
    {f g : Linear (I := I) k U V} (h : Recoupling I χ τ f g) :
    C.fill (Submodule.Quotient.mk f) = C.fill (Submodule.Quotient.mk g) :=
  congrArg C.fill (recoupling_eq I χ τ h)

/-- A one-channel rotation with nonzero coefficient gives equal spans in
an arbitrary fixed diagram context. This includes the seven monomial cases. -/
theorem context_monomial_span {U V X Y : Word S} (C : Context D U V X Y)
    (l r : Raw I U V) (c : k) (hc : c ≠ 0)
    (row : Recoupling I χ τ (atom k l) (c • atom k r)) :
    Submodule.span k {C.fill (ofRaw D l)} = Submodule.span k {C.fill (ofRaw D r)} := by
  have h : ofRaw D l = c • ofRaw D r := by
    change (relationSpace D U V).mkQ _ = c • (relationSpace D U V).mkQ _
    rw [← map_smul]
    exact recoupling_eq I χ τ row
  rw [h, map_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

/-- The forward (5B.5) equation survives every typed context, including contexts
which first graft nontrivial subtrees of arbitrary fixed boundary. -/
theorem context_red_left {X Y : Word S} (C : Context D mmm m X Y) (a : A) :
    C.fill (ThreeRedTrees.PL D a) =
      ∑ b, χ.inverseFourier τ a b • C.fill (ThreeRedTrees.PR D b) := by
  classical
  rw [ThreeRedTrees.change_left_fusion I χ τ, map_sum]
  simp only [map_smul]

/-- The same replacement in the opposite direction has the forward Fourier coefficients. -/
theorem context_red_right {X Y : Word S} (C : Context D mmm m X Y)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (b : A) :
    C.fill (ThreeRedTrees.PR D b) = ∑ a, χ.fourier τ b a • C.fill (ThreeRedTrees.PL D a) := by
  classical
  rw [ThreeRedTrees.change_right_fusion I χ hτ, map_sum]
  simp only [map_smul]

/-- The source-side spans of the two three-red trees agree inside an
arbitrary common context, with the entire outer boundary fixed. -/
theorem context_red_span {X Y : Word S} (C : Context D mmm m X Y)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    Submodule.span k (Set.range (fun a => C.fill (ThreeRedTrees.PL D a))) =
    Submodule.span k (Set.range (fun b => C.fill (ThreeRedTrees.PR D b))) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    change C.fill (ThreeRedTrees.PL D a) ∈ _
    rw [context_red_left]
    exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
  · rintro _ ⟨b, rfl⟩
    change C.fill (ThreeRedTrees.PR D b) ∈ _
    rw [context_red_right I χ τ C hτ]
    exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- The splitting families have the same span in the opposite Hom-space.
The splitting equations follow by resolving the identity in the other bracketing. -/
theorem context_red_split_span {X Y : Word S} (C : Context D m mmm X Y)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    Submodule.span k (Set.range (fun a => C.fill (ThreeRedTrees.IL D a))) =
    Submodule.span k (Set.range (fun b => C.fill (ThreeRedTrees.IR D b))) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    change C.fill (ThreeRedTrees.IL D a) ∈ _
    rw [ThreeRedTrees.change_left_splitting I χ hτ, map_sum]
    exact Submodule.sum_mem _ (fun b _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
  · rintro _ ⟨b, rfl⟩
    change C.fill (ThreeRedTrees.IR D b) ∈ _
    rw [ThreeRedTrees.change_right_splitting I χ τ, map_sum]
    exact Submodule.sum_mem _ (fun a _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end Recoupling
end TYSemigroups.Diagram
