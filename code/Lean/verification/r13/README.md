# R13 verification

Lean 4.19.0, mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The release extends the r12 source archive with SHA-256 `6e0432042188f30917bbd41cc155e512e8b48ece3d980037a8885e6c89ef9f75`.

| Checkout | Command | Result |
|---|---|---|
| Original r12 | `lake build` | [Successful build](baseline-build.log) |
| Original r12 | `lake env lean scripts/CheckAxioms.lean` | [9,485 declarations](baseline-audit.log) |
| Release checkout | `lake build` | [Successful build](build.log) |
| Release checkout | `lake env lean scripts/CheckAxioms.lean` | [12,312 declarations](axioms.log) |
| Fresh checkout, initially zero project build artifacts | `lake build` | [Full build output](clean-build.log) |
| Same fresh checkout | `lake env lean scripts/CheckAxioms.lean` | [Independent axiom audit](clean-axioms.log) |
| Release checkout | `lake env lean scripts/CheckRecognitionDependencies.lean` | [138 verified paths through proof and definition bodies](dependencies.log) |
| Release checkout | `lake env lean scripts/CheckClosureDependencies.lean` | [All 25 r12 paths retained](closure-dependencies.log) |
| Bundled recognition client | `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`, then `lake build` | [Manifest creation](client-update.log) and [build](client.log) |
| Independent sibling client | Same two commands, with the relative package path set to the checkout | [Manifest creation](external-client-update.log) and [build](external-client.log) |
| R12 closure client against r13 | `cd examples/ClosureClient && lake build` | [Applied §§8E–G examples](r12-client.log) |
| Release checkout | `lake env lean verification/r13/PrincipalAxioms.lean` | [Individual axiom reports](principal-axioms.log) |
| Release checkout | `lake env lean verification/r13/OpenTargets.lean` | [Types of the two open propositions](open-targets.log) |

The [source comparison](source-integrity.log) records module counts, audit hashes, and the pinned dependency revisions used for this build. The clean build compiled all project modules from the final sources. Both build directories reused compiled external dependencies at the pinned revisions. The archive excludes build products and dependency checkouts. The root directly imports all 490 library modules. R13 adds 102 modules and retains the contents of every r12 library module. The audit program is byte-identical to the r12 version and has SHA-256 `01b9cf49c708147a338151c38bbe436a9a3d26600a203831a25c1c9812fb880a`. The two axiom audits report only `propext`, `Quot.sound` and `Classical.choice`.

## What the checks cover

The [new dependency check](../../scripts/CheckRecognitionDependencies.lean) follows references in the kernel-checked values of constants, including private proofs. It fails when any specified path disappears. The unital Fourier-table proof reaches the actual vertex normalization, the categorical component pentagon and the inverse associator. The Grothendieck obstruction reaches the finite-length splitting argument. The [r12 dependency check](../../scripts/CheckClosureDependencies.lean) continues to trace the local Hopf and signed braid computations to the pivotal closure. The [paper audit](../../PAPER_AUDIT.md) discusses the hypotheses and outstanding implications.

The separate client uses the project as a Lake path dependency with its own build directory and manifest. Its proofs include existence of a rigid realization, the Fourier entry at an arbitrary pair of channels in a unital basis, the characteristic obstruction and preservation of red and black labels. Its red-square example constructs orthogonal projections and inclusions starting from class equations in the Grothendieck group. The two copies of the client had identical sources. SHA-256 of [Client.lean](../../examples/RecognitionClient/Client.lean) is `1dc8ae0d9cb26b975616a36cdc0022af1a2ba50e6d0ada985abf957fb591070c`. SHA-256 of [SocleChecks.lean](../../examples/RecognitionClient/SocleChecks.lean) is `46adf3e20f7378617b097aaa8b3f22dc53e99f08bda32d498c9672f39f68ca5d`.

[OpenTargets.lean](OpenTargets.lean) gives the remaining propositions of 4E.10 as definitions of type `Prop`. It supplies neither proposition as a hypothesis of a completed theorem. It sits outside the root import.
