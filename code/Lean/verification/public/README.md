# Verification of the paper companion

The library was built using Lean 4.19.0 and the committed Lake manifest. It pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. An initial build compiled every r16 library module from source. The build of the paper companion reused those artifacts for unchanged modules and compiled the two edited modules and their dependants. The kernel replay starts with the external imports and rechecks all project theorem declarations.

The axiom audit checked 14,257 safe declaration records and found only `propext`, `Quot.sound`, and `Classical.choice`. The kernel replay covered 14,173 distinct safe, total declarations across 567 project modules, including all 7,510 distinct project theorems. It skipped 44 compiler-generated partial-recursion helpers, compared 39 repeated theorem records and rechecked the shared external equation `Prod.swap.eq_1`.

| Check | Output |
| --- | --- |
| Library build | [build.log](build.log) |
| Transitive axiom audit | [axioms.log](axioms.log) |
| Lean kernel replay | [kernel-replay.log](kernel-replay.log) |
| Downstream applications to the paper and explicit diagrams | [paper-client.log](paper-client.log) and [printed-examples.log](printed-examples.log) |
| Group-ideal, adjoined-unit and positive-red-power client | [extension-client.log](extension-client.log) |
| Proof dependencies for the paper, including the two printed drawings | [paper-dependencies.log](paper-dependencies.log) |
| Proof dependencies for recognition, Fourier operators, closures and extensions | [recognition](recognition-dependencies.log), [Fourier](fourier-dependencies.log), [closures](closure-dependencies.log), [extensions](extension-dependencies.log) |

Examples 6A.9 and 6B.7 use the lower channel as the source. The public theorems `example6A9_as_printed` and `example6B7_as_printed` give the two coefficients on the matrix unit with source `1` and target `g`. The extension client also checks that the old unit in a proper group ideal differs from the global unit and that the corresponding four-strand summands have nonempty boundary.

From the Lean package directory, run

```sh
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/ReplayProjectProofs.lean
for suite in PaperRelease Recognition FourierEquivalence Closure Extension; do
  lake env lean "scripts/Check${suite}Dependencies.lean" || exit 1
done
(cd examples/PaperReleaseClient && lake build && lake env lean ../../verification/public/PaperClientAxioms.lean)
(cd examples/ExtensionClient && lake build && lake env lean ../../verification/r16/ClientAxioms.lean && lake env lean ../../verification/r16/RedPowerClient.lean)
```

The aggregate SHA-256 for the 567 library source files is `6e1e71771f94ec6fd117117f234bb62ce26d5e74400a552496345ec707ef5d2a`. Hash the public root first, then the sorted paths below `TYSemigroups/`. Each entry consists of its package-relative path, a zero byte and the binary SHA-256 digest of the file contents.
