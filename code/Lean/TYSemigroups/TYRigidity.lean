import TYSemigroups.TYAutomaticDuality
import TYSemigroups.CategoricalTYExistence
import TYSemigroups.ExactPairingBiproduct

/-! # Automatic rigidity of every categorical TY realization
The dual reverses the group labels and fixes red. Finite direct sums use
diagonal cups and caps. Transport along a biproduct decomposition gives both
duals for any object of an arbitrary realization. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
noncomputable section
variable {G k C : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [HasKernels C]
    (X : Option G → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : G => X (some a))]
    (v : ∀ a b : G, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
    (L : ∀ a : G, X (some a) ⊗ X none ≅ X none)
    (R : ∀ a : G, X none ⊗ X (some a) ≅ X none)
    (sq : X none ⊗ X none ≅ ⨁ fun a : G => X (some a))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (unit : 𝟙_ C ≅ X (some 1))

def dualRoot (a : Option G) := a.map (·⁻¹)

include k v L R sq labels unit in
def simplePair (a : Option G) : ExactPairing (X a) (X (dualRoot a)) :=
  match a with
  | none => (red_selfDual (k:=k) X v L R sq labels unit).some
  | some a => (black_inverseDual (k:=k) X v unit a).some

variable [HasFiniteBiproducts C]

/-- An explicit finite sum of dual-labelled summands is both a left and a
right dual of any object admitting the indicated decomposition. -/
def dualPattern {J : Type} [Fintype J] (f : J → Option G) (Y : C)
    (h : Y ≅ ⨁ fun j => X (f j)) :
    let Z := ⨁ fun j => X (dualRoot (f j))
    ExactPairing Y Z × ExactPairing Z Y := by
  let Z := fun j => X (dualRoot (f j))
  let W := fun j => X (f j)
  let p := simplePair (k:=k) X v L R sq labels unit
  letI : ExactPairing (⨁ W) (⨁ Z) := exactPairingBiproduct W Z fun j => p (f j)
  let q (j : J) : ExactPairing (Z j) (W j) := by
    have h : dualRoot (dualRoot (f j)) = f j := by cases f j <;> simp [dualRoot]
    simpa only [Z,W,h] using p (dualRoot (f j))
  letI : ExactPairing (⨁ Z) (⨁ W) := exactPairingBiproduct Z W q
  exact ⟨exactPairingCongrLeft h,exactPairingCongrRight h⟩

/-- The category of an arbitrary realization carries a rigid structure.
The assumptions on the realization consist only of semisimplicity and the
binary monoidal data. -/
def Realization.automaticRigid (M : Realization G k) : RigidCategory M.C := by
  have d (Y : M.C) : ∃ Z : M.C, Nonempty (ExactPairing Y Z × ExactPairing Z Y) := by
    obtain ⟨n,f,⟨h⟩⟩ := M.decomposes Y
    exact ⟨_, ⟨dualPattern (k:=k) M.strand M.blackBlack M.blackRed M.redBlack M.redSquare
      M.labels M.unit.symm f Y h⟩⟩
  exact { rightDual := fun Y => ({rightDual := (d Y).choose, exact := (d Y).choose_spec.some.1} : HasRightDual Y)
          leftDual := fun Y => ({leftDual := (d Y).choose, exact := (d Y).choose_spec.some.2} : HasLeftDual Y) }

end
end TYSemigroups.TYChannels
