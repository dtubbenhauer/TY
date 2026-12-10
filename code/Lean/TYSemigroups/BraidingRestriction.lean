import TYSemigroups.BraidingVertices
import TYSemigroups.IdealRelabelling

/-! Restriction along the actual inclusion of diagram vertices, including
the channel projection and inclusion in a red–red crossing. -/
namespace TYSemigroups.Diagram.Braiding
open IdealRelabelling
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "J" => GroupIdeal.whole A
local notation "ι" => includeIdeal I
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ

private noncomputable def idealOutputs (x y : Option A) : outputs J x y ≃ outputs I ((ι).lbl x) ((ι).lbl y) :=
  Equiv.ofBijective ((ι).output x y) ⟨by
    intro a b h
    apply Subtype.ext
    exact Option.map_injective I.incl_injective (congrArg Subtype.val h),by
    rintro ⟨t,h⟩
    cases x <;> cases y <;> simp [lbl,includeIdeal,outputs,FusionRules.simple] at h
    · obtain ⟨a,rfl⟩ := h
      exact ⟨⟨some a,by simp [outputs,FusionRules.simple,GroupIdeal.whole]⟩,rfl⟩
    all_goals subst t
    · exact ⟨⟨none,by simp [outputs,FusionRules.simple]⟩,rfl⟩
    · exact ⟨⟨none,by simp [outputs,FusionRules.simple]⟩,rfl⟩
    · rename_i a b
      exact ⟨⟨some (a*b),by simp [outputs,FusionRules.simple]⟩,Subtype.ext (congrArg some (I.incl.map_mul a b))⟩⟩

/-- On each generating pair, the existing fully faithful inclusion takes the
restricted crossing to the ambient crossing, as an equality of diagrams. -/
theorem include_restricted_crossing (hc : ∀ s t : S, s*t=t*s)
    (c : (additiveSemigroupal D).Braiding) (x y : Option A) :
    (ι).mapHom χ τ H _ _ (crossingAt J χ (restrictionEquiv I χ H hc c) x y) =
      crossingAt I χ c ((ι).lbl x) ((ι).lbl y) := by
  classical
  let d := diagramCoefficients I χ H c
  let b := diagramCoefficients J χ H (restrictionEquiv I χ H hc c)
  obtain ⟨bb,bm,mb,mm⟩ := restriction_coefficients I χ H hc c
  have value (x y t : Option A) : b.value J x y t = d.value I ((ι).lbl x) ((ι).lbl y) ((ι).lbl t) := by
    have rr (a : A) : (J).retraction a = a := (J).retraction_incl a
    cases x with
    | none =>
      cases y with
      | none =>
        cases t with
        | none => rfl
        | some a =>
          change b.red ((J).retraction a) = d.red (I.retraction (I.incl a))
          rw [rr, I.retraction_incl]
          exact congrFun mm a
      | some a => exact mb a
    | some a =>
      cases y with
      | none => exact bm a
      | some v => exact bb a v
  rw [crossing_expansion J χ H _ mul_comm, map_sum, crossing_expansion I χ H c hc,
    ← (idealOutputs I x y).sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul]
  change (b.value J x y t : k) • (ι).mapHom χ τ H _ _ (compQ D₀ _ _) =
    (d.value I ((ι).lbl x) ((ι).lbl y) ((ι).lbl t) : k) • _
  rw [value]
  apply congrArg
  have comp {U V W : Word A} (f : Hom D₀ U V) (g : Hom D₀ V W) :
      (ι).mapHom χ τ H _ _ (compQ D₀ f g) = compQ D ((ι).mapHom χ τ H _ _ f) ((ι).mapHom χ τ H _ _ g) :=
    ((ι).functor χ τ H).map_comp (X := ⟨U⟩) (Y := ⟨V⟩) (Z := ⟨W⟩) f g
  rw [comp, IdealRelabelling.map_project]
  erw [(ι).map_include χ τ H y x ⟨t,swapAllowed J mul_comm t.2⟩]
  rfl

end TYSemigroups.Diagram.Braiding
