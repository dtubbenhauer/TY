# R12 verification

All commands below exited 0. Lean is 4.19.0 (commit `6caaee842e94`). The committed mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). The r11 input ZIP SHA-256 is `4411aad82eb655a47ded1fce10a46e83c29179a532fad1df106840aaa93424aa`.

| Working directory | Command | Full output |
|---|---|---|
| Untouched r11 source with its compiled project cache | `lake build` | [Baseline build](baseline-build.log) |
| Untouched r11 | `lake env lean scripts/CheckAxioms.lean` | [8,601 declarations](baseline-audit.log) |
| R12 release checkout | `lake build` | [Release build](build.log) |
| R12 release checkout | `lake env lean scripts/CheckAxioms.lean` | [9,485 declarations](axioms.log) |
| Fresh copy of all final Lean sources, initially **zero project build artifacts** | `lake build` | [Complete build output](clean-build.log) |
| Same fresh copy | `lake env lean scripts/CheckAxioms.lean` | [Independent audit](clean-axioms.log) |
| R12 release checkout | `lake env lean scripts/CheckClosureDependencies.lean` | [Proof and definition chains](dependencies.log) |
| Bundled client | `cd examples/ClosureClient && lake build` | [Applied examples and public typechecks](client.log) |
| Independent sibling client | `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` then `lake build` | [Manifest creation](external-client-update.log) · [Applied examples and public typechecks](external-client.log) |

The clean project reused compiled **external** packages at the pinned commits. All project modules compiled from source. The release includes 34 new root-imported modules. The original project modules, audit program, toolchain and repository manifest are byte-identical to r11. SHA-256 of the unchanged audit program is `01b9cf49c708147a338151c38bbe436a9a3d26600a203831a25c1c9812fb880a`.

The client uses the library as a path dependency. The external test copied the bundled client source, toolchain and Lake configuration into a sibling project with its own build directory and a regenerated manifest. Its only configuration change was the relative path to the checkout. Client source SHA-256 is `c753ca5749f5db6497f4049c7ae25046ed51ea828bb272ec6e174f67822a68b4`. The command environment variable used during `lake update` skips bulk downloading unused mathlib modules.

## Dependency checks

`scripts/CheckClosureDependencies.lean` reads proof and definition bodies from Lean's checked environment. It fails if any of 25 specified dependency paths disappears. For example, the actual Hopf closure reaches the categorical cup–cap trace, the signed power theorem uses the inverse categorical crossing, and the framed trefoil reaches both the actual red balancing component and the proved crossing expansion. The coordinate parametrization reaches the character action on refinements and the actual diagram braiding equivalence.

The unchanged repository audit additionally traverses types, proofs, private definitions and library dependencies of all safe project declarations. It reports only `propext`, `Quot.sound`, and `Classical.choice`. A dependency check cannot establish that a theorem's hypotheses match the paper. The [paper audit](../../PAPER_AUDIT.md) discusses that separate question, including the distinction between an assumed scalar pentagon and one extracted from an arbitrary category.

Selected individual `#print axioms` runs are recorded for the [Hopf links](hopf-dependencies.log), [coordinate formulas and path actions](coordinate-dependencies.log), [earlier sections](foundational-dependencies.log), and [rank-two and adjoined-unit examples](klein-and-adjoined-dependency-axioms.log). Their Lean inputs are alongside these logs. [Earlier public declarations checked in a separate client](earlier-declarations.log).
