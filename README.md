# StackMHS

StackMHS constructs functorial rational mixed Hodge structures on the ordinary
cohomology of separated finite-type Deligne–Mumford stacks over ℂ. It also
proves Poincaré duality and the top-weight boundary comparison for a smooth
proper normal crossings pair with a specified atlas.

Start with [Main.lean](StackMHS/Main.lean) for the statements and
[the curve examples](examples/README.md) for computations on the
multiplicative group, punctured smooth curves and a nodal curve. See
the [build instructions](#build) and [mathematical roadmap](docs/MHS.md).

**Source credit.** StackMHS includes [876 complete file ports](docs/PORTS.tsv)
from [OpenAI’s Lean formalizations](https://github.com/openai/math) and
30 additional files that adapt OpenAI code or arguments. The
[source index](docs/OpenAI.md) identifies the two upstream revisions,
the local changes and the comparison proofs developed here.

## Which cohomology?

* For a space `X : TopCat`, [`HsingQ X n`](StackMHS/Betti/Classical/Basic.lean)
  uses mathlib’s `TopCat.toSSet` and rational cochains. It is defined in
  every natural degree, without any finiteness assumption on the space.
  [`Singular.cohomEquiv_natural`](StackMHS/Betti/Classical/Naturality.lean)
  identifies this functor on small spaces with the ported Betti complex
  and proves that the two pullbacks agree.
* For schemes, [`Betti.classicalMHS`](StackMHS/Hodge/Classical.lean) puts the
  filtrations directly on `HsingQ` of the complex points. The
  [constant-sheaf comparison](StackMHS/Betti/Classical/Sheaf.lean) uses
  derived sections on the **topological space** of complex points.
* For stacks, [`DMStack.ofStack`](StackMHS/Hodge/DMStack.lean) takes a
  separated finite-type Deligne–Mumford stack defined in AxiomMath/Stacks.
  The library constructs a presentation and uses the simplicial scheme
  of composable arrows in that presentation. Changing presentations
  gives a canonical isomorphism. For a scheme this agrees naturally with
  the classical singular functor. For the open part of a suitable pair,
  [`NCAtlas.orbitCohomology`](StackMHS/Boundary/AtlasOrbit.lean) compares the
  result with ordinary singular cohomology of a concrete topological space.

```lean
import StackMHS.Main

#check StackMHS.HsingQ
#check StackMHS.Singular.fiberSheafEquiv
#check StackMHS.Betti.classicalMHS
#check StackMHS.Main.stackWeights
#check StackMHS.Main.openComparison
#check StackMHS.Main.topWeight
```

## Scope of the library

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

For $i\geq 0$, [OrbitWeights](StackMHS/Boundary/OrbitWeights.lean) also
gives the quotient on $H^i_{\mathrm{sing}}(|U|;\mathbb Q)$. Here $|U|$ is
the orbit space of the complex points of the open groupoid, with the
quotient topology. The proof transports the filtrations along the orbit
comparison. It requires no properness of the individual charts.

These results use the specified compactified pair. Independence of the
geometric boundary and trace under a change of atlas or compactification
remains open. The library does not yet give intrinsic compact supports
for general stacks or a comparison with an independently constructed
classifying space for every DM stack.

### Using the boundary theorems in Lean

Import `StackMHS.Stacks`. All names in the table belong to
`StackMHS.Boundary.NCAtlas`. The [public import test](tests/BoundaryPublic.lean)
shows the complete inputs and obtains a preimage of any boundary class.

| Result | Lean expression |
| --- | --- |
| Singular-to-stack equivalence | `A.orbitCohomology hS hp n` |
| Singular cohomology quotient | `A.orbitBoundary_surjective hS hp hd k hk hi` |
| Kernel on singular cohomology | `A.orbitBoundary_ker hS hp hd k hk hi` |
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
`hi : i + k + 1 = 2 * (d : ℤ)`. For singular cohomology set `i = (n : ℤ)`
with `n : ℕ`. For a fixed `k`, one can write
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
| [examples](examples/README.md) | Worked computations of mixed Hodge structures on curves |
| [tests](tests) | Applications, signature checks and axiom audits |
| [scripts](scripts) | Dependency inspection and source attribution checks |
| [docs](docs) | Proof guide, references and port inventories |

Import `StackMHS.Stacks` for the fppf quotient-stack statements.
The [duality tests](tests/AtlasGermStack.lean) and [top-weight tests](tests/AtlasGermTate.lean)
show the hypotheses and indexing. Moduli spaces of curves and their graph complexes stay downstream.

## Build

The project uses Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins
mathlib and AxiomMath/Stacks. From the repository root, build the public
overview and run the [boundary application](tests/Main.lean).

```sh
lake build StackMHS.Main
lake env lean tests/Main.lean
```

The worked examples have a separate build target.

```sh
lake build examples
lake env lean tests/CurveExamples.lean
```

The full dependency graph is large. For the linear library alone, use
`lake build StackMHS.Hodge.Basic`. The core import is `StackMHS`, and
`StackMHS.Stacks` adds the algebraic stack and orbit-space results.
To run every regression test after building the overview and examples, use

```sh
lake env bash -c 'for test in tests/*.lean; do lean "$test" || exit 1; done'
```

## Sources, license and citation

The [full port inventory](docs/PORTS.tsv) maps 876 modules to
[openai/math at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence).
After translating imports, 664 bodies match exactly and 212 include local
changes. The [partial adaptations](docs/OpenAI.md#partial-reuse-by-file)
include 26 further files using that revision. The
[singular cochain sources](docs/OpenAI.md#classical-singular-cohomology)
come from [openai/math at 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/Cohomology/Singular).
The four adapted files are listed there separately from the proofs comparing
these two constructions.

Lake supplies [mathlib](https://github.com/leanprover-community/mathlib4)
and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks). The source
index also credits specific arguments adapted from them and earlier work
in the moduli-of-curves project. Mathematical sources appear in the
[reference guide](docs/MHS.md#references-and-checkpoints-for-comparison).

StackMHS is distributed under [Apache 2.0](LICENSE). The upstream license
texts for [OpenAI and Stacks](licenses/OpenAI-math-Apache-2.0.txt) and
[mathlib](licenses/mathlib-Apache-2.0.txt) are included. When citing the
library, use [CITATION.cff](CITATION.cff) and identify the commit you used.
Please also credit the relevant upstream sources when reusing their work.
