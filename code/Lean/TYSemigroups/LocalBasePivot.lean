import TYSemigroups.LocalPivotalAssembly
import TYSemigroups.SingletonPivotalChannel
import TYSemigroups.LocalDoubleDual

/-! Proposition 7D.1: the normalized pivotal structure in the local category. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)

/-- The normalized monoidal natural isomorphism to the actual chosen bidual.
Its components extend the normalized strand comparisons using the tree basis. -/
noncomputable def localBasePivot : LocalPivotalStructure χ H := by
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨H⟩
  exact ⟨strandExtension χ H, monoidal_of_split_bends χ (simpleFusionI_tensor_pivotal χ (τ := τ))⟩

/-- The normalized pivotal component on the simple labelled by t. -/
@[simp] theorem localBasePivot_app (t : Option A) :
    (localBasePivot χ H).val.app (simpleSum (GroupIdeal.whole A) χ (τ := τ) t) =
      strandBidual χ H t := strandExtension_app χ H t

end TYSemigroups.Diagram.ErasedWord
