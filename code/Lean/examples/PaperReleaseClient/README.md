# Paper release client

This Lake project uses the checkout as a path dependency. From this folder run

```sh
lake update
lake build
```

For a sibling checkout change the dependency path in `lakefile.toml` from
`../..` to the path of the TY repository. Copy its `lean-toolchain` unchanged.

`Client.lean` applies the public theorems about the complex associator, braid
commutators, the two printed projector sandwiches, signed positive twist, second indicator
and inequivalence of three-label models with different cohomology classes.
`Client/Classification.lean` tests both directions of the fixed-relabelling
criterion and the red-square splitting in an arbitrary input category.
