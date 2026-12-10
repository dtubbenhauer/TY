# Theorem 4E.10 from a separate project

Run `lake build` in this directory to check the examples. The relative path in `lakefile.toml` points to the root of the checkout. To use the client in a sibling project, copy the client sources and `lean-toolchain`, then set the corresponding dependency in that project's `lakefile.toml`.

```toml
[[require]]
name = "ty-semigroups"
path = "../ty-semigroups"
```

Run `lake update` followed by `lake build`. The client imports `TYSemigroups.TYClassification` for the diagram models and `TYSemigroups.TYParameterRealizations` for arbitrary realizations. The two implications of the diagram classification are used separately. The one-channel examples compare the complex normalizations and treat characteristic two.

`R13Targets.lean` is a byte-for-byte copy of the statements in `verification/r13/OpenTargets.lean`. The first two theorems of `Client.lean` prove exactly those propositions.
