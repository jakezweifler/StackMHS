# StackMHS

Mixed Hodge theory for complex Deligne–Mumford stacks in Lean 4.

**Status.** The project currently defines the module structure and import dependencies.
The constructions and comparison theorem below are goals.

## First theorem

Let $U$ be a smooth connected separated complex Deligne–Mumford stack of pure
dimension $d$ with a smooth proper compactification $X$ and normal crossings
boundary $D$. Write $B$ for the symmetric boundary complex of $(X,D)$.
For $r+k+1=2d$, the goal over $\mathbb{Q}$ is a natural surjection

$$
H^r(U;\mathbb{Q}) \twoheadrightarrow
\widetilde H_k(B;\mathbb{Q}).
$$

First identify reduced boundary cohomology in degree $k$ with
$W_0 H_c^{k+1}(U;\mathbb{Q})$. Transpose the inclusion into compactly supported
cohomology using Poincaré duality and finite-dimensional cellular duality.
The shift comes from counting branches. Level zero is the augmentation and
a cell with $p$ branches has dimension $p-1$.

## Where to work

| Directory | Responsibility |
| --- | --- |
| [Betti](StackMHS/Betti) | Rational cochains, relative cohomology and compact supports on schemes |
| [Descent](StackMHS/Descent) | Étale atlases, Čech nerves and independence of presentation |
| [Hodge](StackMHS/Hodge) | Filtered linear algebra, mixed Hodge structures on stack cohomology and purity |
| [Duality](StackMHS/Duality) | Trace and perfect pairing in complementary degrees |
| [Boundary](StackMHS/Boundary) | Ordered branches, sign action and augmented cochains |
| [Weights](StackMHS/Weights) | Resolution of extension by zero, weight spectral sequence and weight-zero injection |

[Boundary/Comparison.lean](StackMHS/Boundary/Comparison.lean) brings weights and
duality together. The moduli application can import `StackMHS` and match the
boundary cochains with its existing cellular complex. Curves and graph
complexes stay downstream.

## Build

The toolchain is Lean 4.36.0. The mathlib and Stacks revisions match the
moduli project. Keep the committed Lake manifest to reuse those revisions.

```sh
lake build StackMHS
```

For a smaller target, use `lake build StackMHS.Boundary.Basic`.
Import `StackMHS` for the whole library.

### Local cache reuse

When the toolchain and dependency revisions match `../moduli-wt0-research`,
you can link each dependency’s `.lake/build` directory to its counterpart
in that checkout. Keep the project’s own `.lake/build` separate.

To follow the temporary Stacks cache, link `.lake/package-overrides.json`
to `../moduli-wt0-research/.lake/package-overrides.json`. In a new Slurm job,
run `python3 stacks-cache.py use` from the moduli checkout to activate its
cache for both projects. While the cache is inactive, Lake uses the regular
Stacks build. Remove the local links before changing dependency versions
or cleaning shared builds.
