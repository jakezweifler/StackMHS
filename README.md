# StackMHS

Mixed Hodge theory for complex Deligne–Mumford stacks in Lean 4.

The library proves strictness for rational mixed Hodge morphisms and short
exactness of weight steps, graded pieces and Hodge steps. It includes
subquotients, the abelian category, pure graded structures, tensor products,
duals and Tate twists. The geometric development includes singular and
relative cohomology, a finite complex model for schemes, Betti finiteness,
change of coefficients, geometric weights and type (0,0) in degree zero.
The geometric comparison and opposition theorem `Geo.Mixed` is proved.
[Hodge/Scheme](StackMHS/Hodge/Scheme.lean) gives geometric mixed Hodge
structures on ordinary, relative and stabilized simplicial cohomology,
smooth projective purity and smooth or étale Čech descent. Compact supports
use a proper pair, independent of compactification and functorial for proper
pullback and open extension by zero. The localization sequence is exact on
weight steps, graded weight pieces and Hodge steps. For scheme groupoids
with separated finite-type objects and arrows, the library gives a functorial
MHS on nerve cohomology. It factors through localization at fully faithful
smooth covers and split refinements, respects 2-isomorphisms and inverts
smooth Morita equivalences. On schemes it recovers the singular MHS naturally.
With `StackMHS.Stacks`, [DMStack.ofStack](StackMHS/Hodge/DMStack.lean)
applies to separated finite-type DM stacks over a field embedded in ℂ on
the chosen big fppf site. Ordinary cohomology defined by a nerve carries a
rational MHS. The comparison between any two SFT scheme models is canonical.
Pullback is functorial on 1-morphisms modulo 2-isomorphism. The construction
also applies to finite-type stacks with affine diagonal.

For finite G the ordinary MHS of the fppf quotient [X/G] is the invariant
substructure of singular cohomology. Equivariant maps induce the usual
pullback on invariants. A [change of finite group](StackMHS/Hodge/ChangeGroup.lean)
on the same scheme gives a split injection, and a surjective group map
gives an isomorphism. In particular H⁰(BG) is ℚ(0) and all other degrees
vanish. For a proper étale source the whole groupoid MHS
is a direct summand of the object cohomology, pure if the objects are
smooth projective. Compact supports of finite actions are computed using
equivariant compactifications. The [long exact sequence](StackMHS/Boundary/RelativeQuotient.lean)
uses ordinary pullback between the ambient and boundary stacks. Its
[weight formulas](StackMHS/Boundary/RelativeQuotientWeights.lean) compute
the highest compactly supported grade as the kernel on ordinary grades.

For smooth compactifiable schemes of pure dimension $d$, the trace of cup
product gives [rational Poincaré duality](StackMHS/Duality/Poincare.lean)
and an [isomorphism of mixed Hodge structures](StackMHS/Duality/Filtered.lean)
$H^r(U) \cong H_c^{2d-r}(U)^\vee(-d)$. The pairing is independent of the
compactification and invariant under scheme automorphisms.

For a finite group $G$ acting on such a scheme, assume a compatible smooth
quasi-projective compactification and a finite equivariant closed cover
of its boundary with smooth intersections. For $k \geq -1$ the
[quotient stack comparison](StackMHS/Boundary/StackPoincare.lean) gives

$$
H^{2d-k-1}([U/G];\mathbb Q) \twoheadrightarrow
\widetilde H_k(B/G;\mathbb Q).
$$

Here $B/G$ uses the signed chains of ordered strata modulo the group action,
augmented over the orbits of the ambient components. The
[kernel is $W_{2d-1}$](StackMHS/Boundary/StackFilteredPoincare.lean) and
the induced map on $\operatorname{gr}^{W}_{2d}$ is an isomorphism.
These theorems require no supplied pairing.

The [mathematical roadmap](docs/MHS.md) lists the proved results, their
hypotheses and the remaining work. The [upstream source index](docs/OpenAI.md)
traces the geometric comparison proof. See the [Lean tests](tests) for
examples, theorem signatures and axiom checks.

## Poincaré duality and the boundary of a proper DM pair

Fix a smooth proper complex DM stack $X$ of pure dimension $d$ with a
reduced normal crossings divisor $D$, possibly with self-intersections.
Use an [NC atlas](StackMHS/Boundary/NormalCrossings.lean) with separated
finite-type object and arrow schemes and let $U=X\setminus D$.
[Duality on the stack](StackMHS/Boundary/AtlasGermStack.lean) gives a
perfect rational cup and trace pairing. It allows nonproper charts,
source and target maps. For $i+m=2d$, the adjoint is an
[isomorphism of mixed Hodge structures](StackMHS/Boundary/AtlasGermTop.lean)

$$
H^i(U;\mathbb Q) \cong H^m(X,D;\mathbb Q)^\vee(-d).
$$

Write $B$ for the symmetric boundary complex constructed from ordered
distinct branches of the normalization. The augmentation uses the ambient
components. For $k\geq -1$, reduced cohomology in degree $k$ identifies
with [weight zero in relative degree $k+1$](StackMHS/Boundary/PresentationWeightZero.lean).
Dualizing gives a [short exact sequence](StackMHS/Boundary/AtlasGermTate.lean)
of mixed Hodge structures for $i=2d-k-1$,

$$
0 \longrightarrow W_{2d-1} H^i(U) \longrightarrow H^i(U)
\longrightarrow \widetilde H_k(B;\mathbb Q)(-d) \longrightarrow 0.
$$

Thus $\operatorname{gr}^W_{2d} H^i(U)$ is reduced boundary homology
with the Tate structure of type $(d,d)$. For disconnected $X$, the
augmentation has one generator per ambient component. For connected $X$,
this is the usual reduced homology, including degree $-1$.

These results use the specified compactified pair.
Comparisons under changes of compactification and of geometric boundary
atlas, intrinsic compact supports for general stacks and comparison with an
independent construction of stack Betti cohomology remain open.

### Using the boundary theorems in Lean

Import `StackMHS.Stacks`. All names in the table belong to
`StackMHS.Boundary.NCAtlas`. The [public import test](tests/BoundaryPublic.lean)
shows the complete inputs and obtains a preimage of any boundary class.

| Result | Lean expression |
| --- | --- |
| Rational boundary map | `A.stackBoundary hS hp hd k hk hi` |
| Surjectivity | `A.stackBoundary_surjective hS hp hd k hk hi` |
| Kernel $W_{2d-1}$ | `A.stackBoundary_ker hS hp hd k hk hi` |
| Rational top-weight equivalence | `A.stackBoundary_top hS hp hd k hk hi` |
| Top-weight isomorphism of mixed Hodge structures | `A.stackBoundary_topIso hS hp hd k hk hi` |
| Short exact sequence in mixed Hodge structures | `A.stackBoundary_shortExact hS hp hd k hk hi` |

Here `A : NCAtlas (Sp ℂ)` presents the compactified pair. The site contains
the base by `hS`, and `hp` is properness of the structure morphism of
`A.ambientStack hS`. Supply smoothness of the object scheme and `IsSFT`
for both schemes as instances. The proof `hd` says the relative dimension
of the object scheme is `d` everywhere. Use `hk : -1 ≤ k` and
`hi : i + k + 1 = 2 * (d : ℤ)`. For a fixed `k`, one can write
`A.stackBoundary_topIso hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)`.

The [hypothesis audit](docs/MHS.md#hypotheses-of-the-stack-theorems)
explains the bundled data, the maps and their scope.

## Where to work

| Directory | Responsibility |
| --- | --- |
| [Betti](StackMHS/Betti) | Rational cochains, relative cohomology and compact supports on schemes |
| [Geometry](StackMHS/Geometry) | Algebraic and analytic inputs for the comparison theorems |
| [Descent](StackMHS/Descent) | Étale atlases, Čech nerves and independence of presentation |
| [Hodge](StackMHS/Hodge) | Filtered linear algebra, mixed Hodge structures on stack cohomology and purity |
| [Duality](StackMHS/Duality) | Scheme Poincaré duality, descent of cochain germs and integration on étale groupoids |
| [Boundary](StackMHS/Boundary) | Ordered branches, signed resolution, stack duality and top weight |
| [Weights](StackMHS/Weights) | Resolution of extension by zero, weight spectral sequence and weight-zero injection |

Import `StackMHS.Stacks` for the fppf quotient-stack statements.
The [duality tests](tests/AtlasGermStack.lean) and [top-weight tests](tests/AtlasGermTate.lean)
show the hypotheses and indexing. Curves and graph complexes stay downstream.

## Build

The toolchain is Lean 4.36.0. The [Lake manifest](lake-manifest.json)
pins the mathlib and AxiomMath/Stacks revisions.

```sh
lake build StackMHS
```

For the linear library alone, use `lake build StackMHS.Hodge.Basic`.
Import `StackMHS` for the integrated library. Build the additional quotient
stack interface before running the tests, which exercise both entry points
and include checks of hypotheses and axiom reports.

```sh
lake build StackMHS.Stacks
lake env bash -c 'for test in tests/*.lean; do lean "$test" || exit 1; done'
```

## Upstream code

The Betti, Geometry and Hodge directories include ports from
[OpenAI’s Lean formalization](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence).
The [file inventory](docs/PORTS.tsv) maps all 876 complete ports to their originals.
The [index of partial adaptations](docs/OpenAI.md#partial-reuse-by-file) lists
26 other files that credit OpenAI proof steps or methods, along with work
adapted from other sources.

Lake supplies [mathlib](https://github.com/leanprover-community/mathlib4)
and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks). Individual files
credit adapted arguments, including the [equalizer proof](StackMHS/Geometry/Compactified.lean)
and [étale atlas construction](StackMHS/Descent/EtaleAtlasRelation.lean).
The Apache 2.0 license texts for [OpenAI and Stacks](licenses/OpenAI-math-Apache-2.0.txt)
and [mathlib](licenses/mathlib-Apache-2.0.txt) are included.
