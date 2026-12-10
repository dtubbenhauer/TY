# Formalization notes

A Lean 4 formalization of the principal results of the [paper by Super Cao and Daniel Tubbenhauer, arXiv:2609.28957v1](https://arxiv.org/abs/2609.28957v1). The [theorem index](THEOREMS.md) lists the paper numbers, Lean declarations and their hypotheses.

## Build

Install [Elan](https://github.com/leanprover/elan) and Git. From the directory containing `lean-toolchain`, run

```sh
lake build
lake env lean scripts/CheckAxioms.lean
```

For a faster first build, run `lake exe cache get` beforehand to download precompiled mathlib dependencies. Lake uses Lean **4.19.0** and the committed dependency manifest, which pins mathlib **v4.19.0** at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [root import](TYSemigroups.lean) builds every project module. The axiom check traverses the dependencies of every safe kernel declaration in those modules, including private proofs. It accepts `propext`, `Classical.choice` and `Quot.sound`. The GitHub workflow runs the build and audit on pushes and pull requests.

[r16 build, axiom audit and kernel replay](verification/r16/README.md) · [r15 build, axiom audit and client](verification/r15/README.md) · [r14 verification and full command output](verification/r14/README.md) · [r13 verification](verification/r13/README.md) · [r12 verification](verification/r12/README.md)

## R16 unit extension and red-power decompositions

Proposition 3C.9 compares the existing diagram equivalence with the independently defined tensor and associator on finite coordinate vector spaces times the old additive TY diagram category. Example 6E.4 gives actual biproduct isomorphisms at three, four and five strands. At every positive power, the splitting maps identify conjugation of a diagram with its matrix in the fixed-comb basis. Example 3C.8 realizes the doubled group at arbitrary order and proves exactly what its red-channel closures can distinguish. [Theorem index](THEOREMS.md#r16-unit-extension-and-red-power-decompositions) · [Build and proof checks](verification/r16/README.md)

```lean
import TYSemigroups.AdjoinedUnitPairAssociator
import TYSemigroups.Examples.OrderTwoErasedDecompositions
import TYSemigroups.Examples.DoubledGroupAbsorption

open TYSemigroups
#check AdjoinedUnit.vecPlusTY_isMonoidal
#check AdjoinedUnit.vecPlusTY_associator_eq_prescribed
#check Diagram.OrderTwoDecompositions.example6E4_biproducts
#check Diagram.OrderTwoDecompositions.fourRed_empty_summand_iff
#check Examples.DoubledGroup.closed_channels_iff
```

The [separate Lake client](examples/ExtensionClient) uses these declarations on the complex order-two category, both Fourier signs, and the actual global and local units.

## R15 paper-aligned release

The [paper audit](PAPER_AUDIT.md) gives a section-by-section scope statement and the source and target of the first drawings in Examples 6A.9 and 6B.7. The [r15 index](THEOREMS.md#r15-paper-aligned-computations) links the complex Fourier matrices, phase table, commutator closures and degree-two indicator comparison to their Lean declarations.

```lean
import TYSemigroups.Examples.ComplexCyclicFourier
import TYSemigroups.Examples.ComplexThreeRedDrawing
import TYSemigroups.Examples.ComplexCommutatorClosures
import TYSemigroups.Examples.IsingPhaseTable
import TYSemigroups.SecondIndicator
import TYSemigroups.TYClassificationRelabelling

open TYSemigroups
#check Examples.ComplexCyclic.C3_forward
#check Examples.ComplexCyclic.example6A9_as_printed
#check Examples.ComplexCyclic.example6B7_as_printed
#check Examples.ComplexCyclic.quarticCommutator_closure
#check Examples.IsingPhaseTable.red_twist_table
#check Diagram.ErasedWord.secondIndicator_positive_red
#check TYChannels.Realization.classifyDataWithRelabelling
```

The [independent client](examples/PaperReleaseClient) applies the public statements to concrete choices. To reproduce it inside this checkout, run the following after the project build.

```sh
lake env lean scripts/CheckPaperReleaseDependencies.lean
(cd examples/PaperReleaseClient && lake update && lake build)
```

## Monoidal recognition and classification

Theorem 4E.10 starts with the four TY fusion rules in a linear category over an algebraically closed field. `recognizeFusionRules` derives commutativity of its finite label group and gives a linear strong monoidal equivalence to the diagram model. `classifyData` gives the iff in (4E.11), allowing any linear strong monoidal equivalence and including the one-channel group.

```lean
import TYSemigroups.TYClassification
import TYSemigroups.TYParameterRealizations
import TYSemigroups.TYCyclicClasses
import TYSemigroups.GrothendieckDiagramRecognition

open TYSemigroups
#check TYChannels.Realization.realizeFourierModel
#check TYChannels.Realization.classifyData
#check TYChannels.Realization.classifyRealizations
#check TYChannels.Realization.card_cyclic_five
#check FusionSemisimplicity.Grothendieck.sumSubcategory_equivalent_diagram
```

The [standalone client](examples/FourierRecognitionClient/Client.lean) applies the classification in both directions. It also distinguishes the two complex one-channel signs and proves uniqueness in characteristic two. Its [Lake configuration](examples/FourierRecognitionClient/lakefile.toml) uses a path dependency. From the extracted checkout run `cd examples/FourierRecognitionClient && lake update && lake build`.

## From binary fusion to the categorical Fourier matrix

R13 starts with an arbitrary linear monoidal category, simple labels and the four binary TY fusion isomorphisms. In the chosen binary channels the scalar entry is the composite of a left splitting, the associator and a right projection. Expanding the two paths around the categorical pentagon gives (4B.2) on every boundary, including inactive channels. Changing the vertices in the original category puts the whole array in Fourier form. Its column labels are source channels and its row labels are target channels.

In a finite-length right-rigid abelian category, the four TY product identities can instead be given in its exact-sequence Grothendieck group. Lean constructs the red-square biproduct and proves that the original label group is abelian and has nonzero order in the coefficient field. The actual reduced diagrams supply the witness for the converse existence theorem. Lean also constructs duals in every realization. R14 proves both [classification targets from r13](verification/r13/OpenTargets.lean).

The independent black presentation in §2 now has its weighted quotient, actual stacking and horizontal placement, normal forms and a strong equivalence on finite sums. Its arbitrary-category classification gives the relabelling of simples and the class of the actual associator in semigroup cohomology. Positive words work without a global identity. The monoidal construction erases the global identity in a normalized monoid.

```lean
import TYSemigroups.BlackClassification
import TYSemigroups.BlackWeightedJuxtaposition
import TYSemigroups.UnitalCategoricalFourier
import TYSemigroups.TYRigidity
import TYSemigroups.GrothendieckTYObstruction

open TYSemigroups
#check BlackAssociator.classification_iff
#check BlackPresentation.Weighted.tensor_diagram
#check TYChannels.raw_component
#check TYChannels.exists_unital_categorical_fourier_data
#check TYChannels.Realization.nonempty_iff
#check TYChannels.Realization.automaticRigid
#check FusionSemisimplicity.Grothendieck.comm_and_order_of_grothendieck
```

With the path dependency shown below, these imports also work in a separate Lake project. The [recognition client](examples/RecognitionClient/Client.lean) and its [Grothendieck-group applications](examples/RecognitionClient/SocleChecks.lean) contain proofs using the public API. To reproduce its build from this checkout, run

```sh
cd examples/RecognitionClient
lake build
```

## Local Hopf links, braid closures, and coordinate refinements

The §§8E–G theorems start with the braiding on the additive diagram category. The full local trace closes a coupon at the identity of the group ideal, including in a nonunital ambient semigroup. `BraidClosure.closePair_eq_trace` compares the explicit cup–cap closure with the categorical trace for *every* two-red endomorphism. Integer powers use the negative crossing for the inverse. The framing correction inserts the balancing morphism on a strand. The final rank-two examples construct three complex braidings and recover the paper's Hopf and trefoil table. [Theorem index](THEOREMS.md#local-hopf-links-two-strand-closures-and-quadratic-refinements)

```lean
import TYSemigroups.BraidClosureHopf
import TYSemigroups.BraidClosureFraming
import TYSemigroups.QuadraticCoordinateBraidings
import TYSemigroups.Examples.KleinRibbonClosures

open TYSemigroups TYSemigroups.Diagram
#check Hopf.black_transparent_iff
#check BraidClosure.closePair_eq_trace
#check BraidClosure.value_mod_four
#check BraidClosure.trefoil_diagram
#check QuadraticCoordinates.existsUnique_formula
#check Examples.KleinRibbon.trefoil_table
```

For a separate Lake project, use the same `lean-toolchain`, put the following in its `lakefile.toml`, and adjust the relative path to the extracted checkout. Run `lake update` once, then `lake build`. The bundled [example client](examples/ClosureClient/Client.lean) gives applications with hypotheses and actual conclusions.

```toml
[[require]]
name = "ty-semigroups"
path = "../ty-semigroups"
```

From this repository root, audit the new dependency chains and build the bundled client with

```sh
lake env lean scripts/CheckClosureDependencies.lean
(cd examples/ClosureClient && lake build)
```

**Paper coverage.** The principal structural results in §§2–8 have compiled proofs, including categorical recognition and classification in §4, and the actual closures in §§8E–G. The [paper-wide audit](PAPER_AUDIT.md) identifies examples covered by general theorems, explicit computations, and the scope of external comparisons. [R15 verification](verification/r15/README.md)

## Braid matrices, balancing and the positive curl

For a fixed braiding, `Braiding.diagramBalanceEquiv` classifies all balancing natural automorphisms on the actual additive category by the signs in the field. `Braiding.twist_then_drinfeld_eq_pivot` identifies the induced pivot on arbitrary local finite sums. `Braiding.positiveCurl_eq_twist` computes the partial trace of the positive red crossing using that pivot. [Theorem index for §§8C–D](THEOREMS.md#three-strand-braid-matrices-balancing-and-the-positive-curl)

```lean
import TYSemigroups.BalancingPivot
import TYSemigroups.ThreeStrandCrossings

open TYSemigroups.Diagram
#check ThreeRedBraid.braid_relation
#check ThreeRedBraid.common_entry
#check Braiding.diagramBalanceEquiv
#check Braiding.twist_then_drinfeld_eq_pivot
#check Braiding.positiveCurl_eq_twist
```

The [r11 client](examples/RibbonClient/Client.lean) applies these declarations from a separate Lake project. Run its build from the repository root.

```sh
(cd examples/RibbonClient && lake build)
```

## Does a two-red diagram extend to a braiding?

Start with any diagram $z$ in $\operatorname{End}(mm)$. Multiply by each fusion projector $e_a$ to read the scalar $v(a)$ from $z e_a=v(a)e_a$. Theorem `Braiding.existsUnique_braiding_of_redCoupon_iff` tests existence and uniqueness on the entire additive category. It works over the original field, including when the ambient semigroup lacks an identity. The theorem index gives the scalar equations and the precise monoid version. [Lean declarations and hypotheses](THEOREMS.md#recognizing-a-braiding-from-its-redred-diagram)

```lean
import TYSemigroups.RedCrossingExtension

open TYSemigroups.Diagram
#check Braiding.existsUnique_braiding_of_redCoupon_iff
#check Braiding.diagramBraidingEquivAdmissibleRed
#check BlackStrand.spectrum_eq_iff
#check Braiding.no_braiding_of_zero_channel
```

The [example client](examples/BraidingClient/Client.lean) imports the public modules and proves a channel obstruction, the generation criterion, and the dimension-ten example. To check it from the repository root, run

```sh
(cd examples/BraidingClient && lake build)
```

## What do positive red crossings generate?

For any actual braiding and any red power of length at least two,
`Diagram.BlackStrand.power_redBraids_generate_iff` decides whether the
positive crossings generate the whole diagram endomorphism algebra over the
given field. If black labels are available at the first pair, use
`power_generation_criterion`. Its right side is a subgroup calculation
in the finite group ideal. `spectator_eq_clock` rewrites the underlying
split–cross–absorb diagram as the existing Fourier operator. These statements
apply when the ambient semigroup has no identity. [Declarations and hypotheses](THEOREMS.md#first-site-black-strands-and-red-braid-generation)

```lean
import TYSemigroups.ClockMembership

open TYSemigroups TYSemigroups.Diagram

#check BlackStrand.spectator_eq_clock
#check BlackStrand.existsUnique_firstSiteCriterion
#check BlackStrand.power_generation_criterion
#check BlackStrand.power_redBraids_generate_iff
#check BlackStrand.orderedBasis_mem_firstSiteBraidAlgebra_iff
#check BlackStrand.powerBraidAlgebraOrderIso
```

For a concrete comparison, import `TYSemigroups.Examples.BlackStrandRanks`.
The first projection of `TYSemigroups.Examples.BlackStrandAccess.three_strand_dimensions`
gives dimension 10 and the second gives 16. Both examples use the same
complex braiding parameters and three red strands.

## Where to start

- [Classification.lean](TYSemigroups/Classification.lean) proves Lemma 3C.4 in both directions. It constructs a group on the subtype `{s // 0 < n s}` with the original multiplication and identifies `n` as a constant positive multiple of its indicator.
- [GlobalRule.lean](TYSemigroups/GlobalRule.lean) proves Theorem 3B.2. The two reassociators give isomorphisms between biproducts. Taking `dim Hom(B t, -)` gives the two fibre sums. Under the full rule each fibre has multiplicity one, so every left and right translation is bijective. The recovered group has the original semigroup product.
- [ThreeRedDiagrams.lean](TYSemigroups/ThreeRedDiagrams.lean) proves the projector sandwich in the presented Hom-space. [ThreeRedEvaluation.lean](TYSemigroups/ThreeRedEvaluation.lean) sends the tree pairs to elementary matrices. [ThreeRedAlgebra.lean](TYSemigroups/ThreeRedAlgebra.lean) identifies the full endomorphism algebra and proves generation.
- [PathEvaluation.lean](TYSemigroups/PathEvaluation.lean) verifies the defining relations on concrete path matrices. [FixedComb.lean](TYSemigroups/FixedComb.lean) proves spanning by rotating arbitrary subtrees and inducting on diagrams. [FixedTreeBasis.lean](TYSemigroups/FixedTreeBasis.lean) gives the basis and Hom dimensions for all nonempty words.
- [TreeBasisEquivalence.lean](TYSemigroups/TreeBasisEquivalence.lean) proves the strong semigroupal equivalence of Theorem 5D.3 on finite sums of nonempty words. [FamilyAssociatorEntries.lean](TYSemigroups/FamilyAssociatorEntries.lean) computes the entries of its target associator.
- [ErasedMonoidalEquivalence.lean](TYSemigroups/ErasedMonoidalEquivalence.lean) gives the monoidal equivalence for a finite monoid, including the empty boundary. [ErasedMonoidalExample.lean](TYSemigroups/ErasedMonoidalExample.lean) checks Example 5E.4 with the categorical tensor unit and the tensor square of the red strand.
- [MixedAbsorption.lean](TYSemigroups/MixedAbsorption.lean) constructs the block-by-block diagram of Proposition 5E.3. [MixedHomDimension.lean](TYSemigroups/MixedHomDimension.lean) proves its closed Hom-dimension formula. [ErasedMixedDimension.lean](TYSemigroups/ErasedMixedDimension.lean) includes the empty word for monoids.
- [Example6A9.lean](TYSemigroups/Example6A9.lean) checks the off-diagonal picture over the field of thirteen elements. The theorem index gives the source and target of each orientation in Example 6A.9 of arXiv v1.
- [RedPowerPresentation.lean](TYSemigroups/RedPowerPresentation.lean) proves Theorem 6C.1 for every red power of length at least two. [RedPathFormulas.lean](TYSemigroups/RedPathFormulas.lean) computes each placed diagram on the splitting trees, and [RedFive.lean](TYSemigroups/RedFive.lean) checks all four sites on five strands.
- [RedSandwichCellularity.lean](TYSemigroups/RedSandwichCellularity.lean) proves Proposition 6D.1 for the diagram tree pairs. [RedSimpleClassification.lean](TYSemigroups/RedSimpleClassification.lean) classifies arbitrary simple left modules of red powers in Proposition 6D.4. [ErasedSimpleModules.lean](TYSemigroups/ErasedSimpleModules.lean) treats the empty word of a monoid.
- [LocalRigidity.lean](TYSemigroups/LocalRigidity.lean) constructs the dual of a finite sum of local words. [AmbientRigidityCriterion.lean](TYSemigroups/AmbientRigidityCriterion.lean) proves the ambient duality and rigidity criteria.
- [DiagramTemperleyLieb.lean](TYSemigroups/DiagramTemperleyLieb.lean) constructs the algebra map of Proposition 7C.1 and identifies its generators with the placed cup–cap diagrams.

For Proposition 7D.1, `ErasedWord.localPivotalEquiv χ H` classifies all pivotal structures on finite sums of local diagrams over the coefficient field. Here `H` is the proof of `(Fintype.card A : k) * τ^2 = 1`. Lemma 7F.1 evaluates the full and second-strand partial traces of the channel projectors and the full traces of the three-red matrix units. [Pivotal structures and trace declarations](THEOREMS.md#proposition-7d1-and-lemma-7f1-pivotal-structures-and-traces)

For Proposition 7G.1, `RedPowerTrace.normalized I χ ρ n hn` is the normalized pivotal closure on the ambient diagram algebra. Theorem `normalized_powerOrderedBasis` computes it on Fourier words, and `normalized_last_site` applies to an arbitrary coupon on a positive red power. The same index gives the §7E bends, cap slides and rotation of the cup. [Pivotal diagram identities and the normalized red-power trace](THEOREMS.md#pivotal-diagram-identities-and-the-normalized-red-power-trace)

Theorem 8B.5 classifies all braidings on finite sums of diagrams in the fixed normal gauge. Use `Diagram.Braiding.diagramBraidingEquiv` for the equivalence with quadratic refinements and their normalization, and `Diagram.Braiding.crossing_normal_form` to rewrite an actual crossing in the quotient. The monoid version is `Diagram.Braiding.reducedBraidingEquiv`. [Declarations, field hypotheses and examples](THEOREMS.md#braidings-in-the-normal-gauge)

To use the results in another Lean file, start with `import TYSemigroups`. For example,

```lean
import TYSemigroups

#check TYSemigroups.Diagram.Braiding.diagramBraidingEquiv
#check TYSemigroups.Diagram.Braiding.crossing_normal_form
#check TYSemigroups.Diagram.Braiding.restriction_natural_inclusion
#check TYSemigroups.Diagram.Braiding.reducedBraidingEquiv
#check TYSemigroups.nonzero_multiplicityEquations_iff
#check TYSemigroups.ChannelData.translations_bijective
#check TYSemigroups.Diagram.ThreeRedTrees.triple_projector
#check TYSemigroups.Diagram.ThreeRedTrees.endThreeEquiv
#check TYSemigroups.Diagram.treeBasisSemigroupalEquivalence
#check TYSemigroups.Diagram.ErasedWord.monoidalEvaluationEquivalence
#check TYSemigroups.Diagram.mixedWordAbsorption
#check TYSemigroups.Diagram.mixedWord_finrank
#check TYSemigroups.Diagram.ErasedWord.mixedWord_finrank
#check TYSemigroups.Diagram.Example5E4.monoidal_tensor_dimensions
#check TYSemigroups.Diagram.RedSites.powerPresentationEquiv_generator
#check TYSemigroups.Diagram.RedSites.powerOrderedBasis_apply
#check TYSemigroups.Diagram.RedCells.redPower_sandwichCellular
#check TYSemigroups.Diagram.RedCells.redPower_simpleClassification
#check TYSemigroups.Diagram.ErasedWord.emptyColumn_exhausts
#check TYSemigroups.Diagram.ErasedWord.groupIdealAdditiveRigid
#check TYSemigroups.Diagram.ErasedWord.ambientRigid_iff
#check TYSemigroups.Diagram.RedSites.powerTemperleyLiebRepresentation_generator
```

## Use Proposition 7C.4 from a separate Lake project

Place the extracted checkout in a directory named `ty-semigroups` beside your own project directory. In your project, copy the pinned toolchain file with `cp ../ty-semigroups/lean-toolchain .`. A minimal `lakefile.toml` is

```toml
name = "ty-client"
version = "0.1.0"
defaultTargets = ["Client"]

[[require]]
name = "ty-semigroups"
path = "../ty-semigroups"

[[lean_lib]]
name = "Client"
```

Put the following in `Client.lean` and run `lake build` from your own project directory. If you already have the pinned dependencies cached, you can run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` first to skip the automatic mathlib cache download. This tests a TL expression against the entire kernel for either complex root of δ² = 2.

```lean
import TYSemigroups.ComplexOrderTwo

open TYSemigroups

example {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal ComplexOrderTwo.C₂ S)
    {δ : ℂ} (hδ : δ ^ 2 = 2) (n : ℕ) (hn : 2 ≤ n) (x : TemperleyLieb.TL δ n) :
    ComplexOrderTwo.representation I hδ n hn x = 0 ↔ x ∈ TemperleyLieb.orderTwoIdeal δ n :=
  ComplexOrderTwo.representation_eq_zero_iff I hδ n hn x
```

For the two- and three-strand proofs, see [the client examples](TYSemigroups/Examples/OrderTwoTemperleyLieb.lean). They use the same import. To compile them as your own module, copy that file to `Client.lean` and run `lake build` again. To use the quotient equivalence over any field with normalized order-two TY data, import `TYSemigroups.OrderTwoTemperleyLieb`. The ordered basis in the quotient and the equality criterion for two TL expressions are in `TYSemigroups.OrderTwoEvaluation`.
