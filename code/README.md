# Lean verification and diagram calculations

See the [repository README](../README.md) for setup and build instructions.

- [Lean/](Lean/README.md) contains the Lean source, its public import, the pinned dependencies, the axiom checker and the kernel replay.
- [The proof map](Lean/proof-map.md) gives the declarations corresponding to each of the 76 numbered statements in Sections 2–8.
- [Worked examples](Lean/TYSemigroups/Examples/) specialize the general constructions. [Separate Lake clients](Lean/examples/) exercise the public declarations, including on a proper group ideal.

## Scope

The recognition theorem starts with the fusion isomorphisms of a semisimple category and constructs the ordinary TY equivalence. The global construction starts with an abelian group ideal and normalized TY data and produces the diagram category on the ambient semigroup. The [assumptions and conventions](Lean/ASSUMPTIONS.md) describe these inputs, the proper-ideal unit and the topological interpretation of a braid closure.

## Verification records

The [public verification report](Lean/verification/public/README.md) applies to the sources in this repository. The other directories under [verification/](Lean/verification/) preserve earlier development records. In particular, the old r16 reports used the opposite outer channels when they identified the first drawn sandwiches of Examples 6A.9 and 6B.7. The public example checks the drawings with the input at the bottom. The coefficient in the first drawing of 6A.9 is $\zeta/3$.

The manuscript and figure sources are in [paper/](../paper/README.md) and [figures/](../figures/README.md).
