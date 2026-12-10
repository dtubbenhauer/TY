# R14 verification

This release uses Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The toolchain file, Lake manifest and axiom checker are unchanged. The [input provenance](baseline-provenance.log) records the r13 source digest and every external dependency revision.

| Checkout | Command | Recorded result |
|---|---|---|
| Restored r13 with zero compiled project modules | `lake build` | [Full baseline build](baseline-build.log) |
| Same r13 checkout | `lake env lean scripts/CheckAxioms.lean` | [12,312 declarations](baseline-audit.log) |
| R14 release | `lake build` | [Successful full build](build.log) |
| R14 release | `lake env lean scripts/CheckAxioms.lean` | [13,015 declarations](axioms.log) |
| Independent source checkout | `lake build` | [All 39 new modules and the root rebuilt from source](source-build.log) |
| Same independent source checkout | `lake env lean scripts/CheckAxioms.lean` | [Independent audit](source-audit.log) |
| Release | `lake env lean scripts/CheckFourierEquivalenceDependencies.lean` | [Paths through proof and definition bodies](dependencies.log) |
| Release | `lake env lean scripts/CheckRecognitionDependencies.lean` | [All 138 r13 paths](previous-recognition-dependencies.log) |
| Release | `lake env lean scripts/CheckClosureDependencies.lean` | [All 25 r12 paths](previous-closure-dependencies.log) |
| Sibling Lake client with its own manifest and build directory | `lake update`, then `lake build` | [Update](external-client-update.log) and [build](external-client.log) |
| Bundled copy of the client | `lake update`, then `lake build` | [Update](bundled-client-update.log) and [build](bundled-client.log) |

The independent source build reused the 490 r13 modules rebuilt from byte-identical sources during the baseline run, and the pinned external packages. It began with zero r14 modules and no compiled root. The [staging record](source-verification.log) gives the source count and root digest. The [integrity check](source-integrity.log) compares archived r13 source, dependency pins, root imports and the audit script. Both final audits permit only `propext`, `Quot.sound` and `Classical.choice`.

The separate [client](../../examples/FourierRecognitionClient/Client.lean) imports the public modules. Its first two theorems prove a byte-identical copy of the original r13 target propositions. They quantify over an arbitrary realization and over possibly different source and target black groups. The other applications test the two directions separately, the opposite normalizations over ℂ, the characteristic-two case and the unit-channel obstruction. [Individual client axiom reports](client-axioms.log) · [Client source comparison](client-provenance.log).

In the new dependency check the model-table proof reaches contractions of genuine splitting and fusion trees across the diagram associator. The necessity proof reaches transport by the monoidal functor. Sufficiency reaches the extension of the tensorator and the associativity proof on finite sums. The Grothendieck classification reaches the splitting of the original red square. The checker fails if any of its declared paths is absent.
