# R16 verification

The source checkpoint was `TY_Lean_2026-11-27_Paper_Aligned_Diagram_Computations_r15.zip`, SHA-256 `af051137bb253817e0e3dd5e4cd108d50a8359d7d6517f8e400a71ac7710ac06`. Lean is 4.19.0 and the mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project configuration, manifest, toolchain pin, original axiom checker and all 551 existing library modules match the checkpoint byte for byte. The public root imports all 566 library modules. [Integrity report](source-integrity.log)

## Reproduce

From the extracted `ty-semigroups` directory run

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/CheckExtensionDependencies.lean
lake env lean scripts/ReplayProjectProofs.lean
(cd examples/ExtensionClient && lake update && lake build)
(cd examples/ExtensionClient && lake env lean ../../verification/r16/ClientAxioms.lean)
(cd examples/ExtensionClient && lake env lean ../../verification/r16/RedPowerClient.lean)
```

## Project verification

| Run | Complete output |
|---|---|
| Fresh r15 baseline | [Build](baseline-build.log) · [Axiom audit, 13,729 declarations](baseline-axioms.log) |
| R16 release | [Build](build.log) · [Axiom audit, 14,255 declarations](axioms.log) |
| Independent source build of the frozen release | [First 13 new modules](independent-initial-build.log) · [Final two modules and public root](independent-build.log) · [Independent axiom audit](independent-axioms.log) |
| New proof and definition dependencies | [47 required paths](extension-dependencies.log) |
| Historical dependency suites | [25 closure paths](closure-dependencies.log) · [51 Fourier equivalence paths](fourier-dependencies.log) · [138 recognition paths](recognition-dependencies.log) · [76 paper-release paths](paper-dependencies.log) |
| Separate Lake project using the checkout as a path dependency | [Fresh client manifest](sibling-client-update.log) · [Build](sibling-client-build.log) · [Axioms of the 13 client applications](sibling-client-axioms.log) |
| Bundled copy of that client | [Resolution](bundled-client-update.log) · [Build](bundled-client-build.log) |

The baseline started with no project build artifacts. It shared pinned external dependency caches. The independent r16 checkout took the unchanged module artifacts from that fresh baseline, then compiled all 15 r16 modules from source in two stages. Its final Lean library sources and public import file matched the release. Both final audits reported exactly

```text
Axiom audit passed for 14255 project declarations: [propext, Quot.sound, Classical.choice]
```

## Kernel replay

As a separate test, `scripts/ReplayProjectProofs.lean` starts with the external imports and uses Lean 4.19.0’s kernel to replay the project declarations. The release replay covered 14,171 distinct safe, total declarations across 567 modules including the root, with all 7,508 distinct project theorems. It checked 39 identical repeated theorem records and rechecked the one shared external equation, `Prod.swap.eq_1`, at a fresh name. Lean’s replay omits 44 compiler-generated partial recursion helpers. The original full dependency audit includes those safe helper records in its count. [R16 replay](kernel-replay.log) · [R15 replay](baseline-kernel-replay.log) · [Independent source identity](independent-source.log)

A further [downstream application](RedPowerClient.lean) proves the joint statement for arbitrary positive powers, arbitrary normalized TY data and arbitrary universes. For the same evaluated object it proves zero Vec support and existence of the isomorphism with the original reduced red word in the old category. It compiled in the separate client’s environment. [Output and axioms](red-power-client.log)

## Mathematical checks

* The tensor comparison tests arbitrary linear maps. The associator comparison reaches the independent old-channel matrix, the separately verified unit-channel overlaps, and the actual monoidal evaluation on reduced diagrams. Names ending in `_map` for the tensorator and unit comparison refer to the functor of the same equivalence.
* The biproduct comparisons reach both tree cancellation and the resolution of the identity. Their entries in endomorphism calculations are the corresponding morphisms on the one-strand summands. The product of the two placed coupons has opposite signs on its two off-diagonal entries.
* The doubled-group result passes through the injective two-red clock, the fusion projectors and their local pivotal closures. A separate client checks equal results for the two copies of the same label and distinguishes different labels.
* The source check covers prohibited proof placeholders, project axiom declarations and unsafe proof shortcuts in the new modules. The project-wide axiom audit traverses the dependencies of every safe declaration, including private ones. The historical proof-dependency logs matched the r15 outputs byte for byte.

The [paper ledger](../../PAPER_AUDIT.md) records the coefficient correction to Example 6A.9 and the scope of the comparison to Shimizu's degree-two operator.
