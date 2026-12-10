import TYSemigroups.IdealRelabelling
import TYSemigroups.RedLocalSnakes
import TYSemigroups.BlackSnake

/-! The local duality maps under the inclusion of ideal-labelled words.
All four maps have their prescribed trivalent vertices in the ambient
semigroup, without a choice of a global tensor unit. -/

namespace TYSemigroups.Diagram.IdealRelabelling

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "J" => GroupIdeal.whole A
local notation "F" => includeIdeal I

/-- The local red cup becomes precisely the splitting at the ambient ideal strand. -/
theorem includeIdeal_map_cup :
    (F).mapHom χ τ hτ _ _ (RedDuality.cup J χ 1 rfl) = RedDuality.cup I χ I.localUnit rfl :=
  (F).map_include χ τ hτ none none _

/-- The local red cap becomes the fusion at the same strand, scaled by τ⁻¹. -/
theorem includeIdeal_map_cap :
    (F).mapHom χ τ hτ _ _ (RedDuality.cap J χ 1 rfl) = RedDuality.cap I χ I.localUnit rfl := by
  unfold RedDuality.cap
  rw [map_smul]
  exact congrArg (τ⁻¹ • ·) ((F).map_project χ τ hτ none none _)

/-- The local black cup opens the local unit into the labels a and a⁻¹. -/
theorem includeIdeal_map_blackCup (a : A) :
    (F).mapHom χ τ hτ _ _ (localBlackFusion J χ a).inv = (localBlackFusion I χ a).inv :=
  (F).map_include χ τ hτ _ _ _

/-- The local black cap closes the oppositely ordered pair to the same local unit. -/
theorem includeIdeal_map_blackCap (a : A) :
    (F).mapHom χ τ hτ _ _ (localBlackEvaluation J χ a).hom = (localBlackEvaluation I χ a).hom :=
  (F).map_project χ τ hτ _ _ _

end TYSemigroups.Diagram.IdealRelabelling
