import TYSemigroups.LocalPentagon
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Existence of local TY parameters (Theorem 4E.10)

The cyclic factor in the structure theorem is isomorphic to its character
group over a field with enough roots of unity. Every such pairing on a cyclic
group is symmetric, as one sees by writing both inputs as powers of a generator.
The product of these pairings separates the elements of the entire group.
-/

namespace TYSemigroups.TYBicharacter

variable {A B k : Type*} [CommGroup A] [CommGroup B] [Field k]

/-- Pull a symmetric nondegenerate pairing back along a group isomorphism. -/
def pullbackEquiv (χ : TYBicharacter B k) (e : A ≃* B) : TYBicharacter A k where
  pairing := (MonoidHom.compHom' e.toMonoidHom).comp (χ.pairing.comp e.toMonoidHom)
  symmetric a b := χ.symmetric (e a) (e b)
  nondegenerate a ha := by
    obtain ⟨b, hb⟩ := χ.nondegenerate (e a) (fun h => ha (e.map_eq_one_iff.mp h))
    exact ⟨e.symm b, by simpa using hb⟩

/-- Product pairing. Testing against a single nonidentity coordinate detects
every nonidentity tuple. The empty product covers the trivial group. -/
noncomputable def piPairing {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] (χ : ∀ i, TYBicharacter (G i) k) :
    TYBicharacter (∀ i, G i) k := by
  classical
  let p (a : ∀ i, G i) : (∀ i, G i) →* kˣ :=
    { toFun := fun b => ∏ i, (χ i).pairing (a i) (b i)
      map_one' := by simp
      map_mul' := by intro b c; simp [Finset.prod_mul_distrib] }
  refine ⟨{ toFun := p
            map_one' := by ext b; simp [p]
            map_mul' := by intro a b; ext c; simp [p, Finset.prod_mul_distrib] },
    fun a b => Finset.prod_congr rfl (fun i _ => (χ i).symmetric _ _), ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 1 := by
    contrapose! ha
    exact funext ha
  obtain ⟨b, hb⟩ := (χ i).nondegenerate _ hi
  refine ⟨Pi.mulSingle i b, ?_⟩
  change (∏ j, (χ j).pairing (a j) (Pi.mulSingle i b j)) ≠ 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simpa using hb
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]

/-- A cyclic group paired with its character group. Evaluating the second
argument against the chosen character of the first gives a symmetric pairing. -/
noncomputable def cyclicOfEnoughRoots (G : Type*) [CommGroup G] [Finite G]
    [IsCyclic G] [HasEnoughRootsOfUnity k (Nat.card G)] : TYBicharacter G k := by
  classical
  let e := (IsCyclic.monoidHom_equiv_self G k).some.symm
  refine ⟨e.toMonoidHom, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    intro a b
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_zpow]
    change (e g g ^ i) ^ j = (e g g ^ j) ^ i
    rw [← zpow_mul, ← zpow_mul, mul_comm]
  · intro a ha
    change ∃ b, e a b ≠ 1
    contrapose! ha
    exact e.map_eq_one_iff.mp (MonoidHom.ext ha)

/-- The algebraically closed field assumption supplies a symmetric perfect
pairing whenever the group order is nonzero in that field (Theorem 4E.10). -/
theorem nonempty_of_card_ne_zero (A k : Type*) [CommGroup A] [Fintype A] [Field k]
    [IsAlgClosed k] (hN : (Fintype.card A : k) ≠ 0) : Nonempty (TYBicharacter A k) := by
  classical
  obtain ⟨ι, instι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  letI (i : ι) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let G (i : ι) := Multiplicative (ZMod (n i))
  have card : Fintype.card A = ∏ i, n i := by
    simpa only [Fintype.card_pi, Fintype.card_multiplicative, ZMod.card] using Fintype.card_congr e.toEquiv
  have valid (i : ι) : NeZero (Nat.card (G i) : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    constructor
    intro hi
    apply hN
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [card, hq, Nat.cast_mul, hi, zero_mul]
  let χ i : TYBicharacter (G i) k := cyclicOfEnoughRoots (G i)
  exact ⟨(piPairing χ).pullbackEquiv e⟩

/-- Necessary and sufficient field condition for the existence of normalized
TY parameters on an arbitrary finite abelian group over an algebraically closed field. -/
theorem normalizedData_nonempty_iff (A k : Type*) [CommGroup A] [Fintype A] [Field k]
    [IsAlgClosed k] : (∃ (_ : TYBicharacter A k) (τ : k), (Fintype.card A : k) * τ ^ 2 = 1) ↔
      (Fintype.card A : k) ≠ 0 := by
  constructor
  · rintro ⟨_, τ, h⟩ hz
    simp [hz] at h
  · intro hN
    obtain ⟨χ⟩ := nonempty_of_card_ne_zero A k hN
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (Fintype.card A : k)⁻¹ zero_lt_two
    exact ⟨χ, τ, hτ ▸ mul_inv_cancel₀ hN⟩

end TYSemigroups.TYBicharacter
