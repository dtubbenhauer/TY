# Verification of the paper-aligned release

Run from the repository root with the pinned Lean 4.19.0 toolchain. The manifest pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/CheckPaperReleaseDependencies.lean
```

| Check | Result and complete log |
|---|---|
| r14 baseline, before edits | [Build](baseline-r14-build.log) and [13,015-declaration audit](baseline-r14-axioms.log) passed. |
| r15, public root import | [Build](build.log) and [13,729-declaration audit](axioms.log) passed. |
| Independent checkout starting with an empty TY build directory | [Phase one](from-empty-initial-build.log) built all 529 unchanged modules from source. [Phase two](from-empty-release-build.log) built every one of the 22 new modules and the updated root from source. Only the pinned external package caches were shared with the development checkout. The [source snapshots](independent-source.log) record the public import file checked at each update. The [independent audit](from-empty-release-axioms.log) gave the identical output. |
| New categorical and numerical results | [76 required paths](paper-dependencies.log) through definition and proof bodies. Each failed search would stop the check with an error. |
| Existing dependency suites, run on both r14 and r15 | The r15 runs reproduce the r14 results byte for byte. [138 recognition paths](release-recognition-dependencies.log), [51 Fourier equivalence paths](release-fourier-equivalence-dependencies.log), [25 closure paths](release-closure-dependencies.log). |
| Separate Lake clients | The [sibling](external-client-update.log) and [bundled](bundled-client-update.log) projects resolved the path dependency with their respective manifests. Both [sibling](external-client-build.log) and [bundled](bundled-client-build.log) builds succeeded. The [client axiom report](client-axioms.log) covers ten applications, including a fixed C₅ relabelling, the original-category splitting, both commutator closures the negative cubic second indicator, and inequivalence for distinct three-label cohomology classes. |

The [source integrity check](source-integrity.log) verifies every archived r14 library module, all dependency revisions, the original axiom checker, all 551 public root imports and identical Lean source for the two clients. The [classification audit](ClassificationScope.md) gives the input and output of each §4E statement.

The r15 dependency check includes the two rigid Hom adjunctions defining the second-indicator turn, the splitting-tree coordinates of the actual associator, the diagrams in the two commutators and their categorical closure, and the positive pivotal structure used for the phase table. In (4E.11) it follows necessity to the parameter extraction from an equivalence, and sufficiency to the tensorator for the specified relabelling.

For the independent applications run `lake update` and `lake build` in [examples/PaperReleaseClient](../../examples/PaperReleaseClient). From that folder the axiom report can also be reproduced with `lake env lean ../../verification/r15/ClientAxioms.lean`.
