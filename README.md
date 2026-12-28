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

Comparison with an independent theory of stack Betti cohomology, compact
supports for general stacks and the boundary comparison for arbitrary
normal crossings remain open.

## General boundary comparison goal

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
| [Geometry](StackMHS/Geometry) | Algebraic and analytic inputs for the comparison theorems |
| [Descent](StackMHS/Descent) | Étale atlases, Čech nerves and independence of presentation |
| [Hodge](StackMHS/Hodge) | Filtered linear algebra, mixed Hodge structures on stack cohomology and purity |
| [Duality](StackMHS/Duality) | Scheme Poincaré duality, functoriality under isomorphisms and the Tate-valued pairing |
| [Boundary](StackMHS/Boundary) | Ordered branches, sign action and augmented cochains |
| [Weights](StackMHS/Weights) | Resolution of extension by zero, weight spectral sequence and weight-zero injection |

[Boundary/Comparison.lean](StackMHS/Boundary/Comparison.lean) brings weights and
duality together. The moduli application can import `StackMHS` and match the
boundary cochains with its existing cellular complex. Curves and graph
complexes stay downstream.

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

Individual ports retain their source paths and changes. The original OpenAI
Lean files are covered by the [Apache 2.0 license](licenses/OpenAI-math-Apache-2.0.txt).
Adaptations from mathlib retain the [mathlib license](licenses/mathlib-Apache-2.0.txt).
The library uses the project's pinned Lean and mathlib versions throughout.
