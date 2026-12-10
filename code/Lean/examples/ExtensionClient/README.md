# Using the r16 declarations

This is a separate Lake package. Its only direct dependency is the TY checkout. With the checkout extracted, build the project from its root, then run

```sh
cd examples/ExtensionClient
lake update
lake build
lake env lean ../../verification/r16/ClientAxioms.lean
```

For a sibling project next to a checkout named `ty-semigroups`, copy `Client.lean`, `lean-toolchain` and `lakefile.toml` to the sibling. In its `lakefile.toml` use

```toml
[[require]]
name = "ty-semigroups"
path = "../ty-semigroups"
```

Run `lake update` and `lake build` in the sibling. The module names in `Client.lean` are public imports. For example, `TYSemigroups.AdjoinedUnitPairAssociator` exports the associator comparison on arbitrary pairs of finite vector spaces and old diagrams. `TYSemigroups.Examples.OrderTwoErasedDecompositions` exports the three biproduct isomorphisms on reduced monoid words.

The client checks thirteen applications. These include the negative complex Fourier normalization, the positive normalization on the strong monoidal equivalence, the two different unit conventions for the four-strand decomposition, and a signed off-diagonal entry of the composite of the two placed Fourier coupons.
