# Weights on the first cohomology of curves

All three examples use [rational singular cohomology](../StackMHS/Betti/Classical/Basic.lean)
of the complex points with their analytic topology. In Lean, [`H1 X`](../StackMHS/Hodge/ClassicalFirst.lean) is the
[mixed Hodge structure](../StackMHS/Hodge/Classical.lean) on
`HsingQ (TopCat.of (points X)) 1`. The function `multiplicity X k` gives
the dimension of its weight-$k$ graded piece.

| Curve | $\dim\mathrm{Gr}^W_0$ | $\dim\mathrm{Gr}^W_1$ | $\dim\mathrm{Gr}^W_2$ | $b_1$ |
| --- | ---: | ---: | ---: | ---: |
| [Multiplicative group](Gm.lean) | 0 | 0 | 1 | 1 |
| [Smooth genus-$g$ curve with $n$ punctures](PuncturedCurve.lean) | 0 | $2g$ | $\max(n-1,0)$ | $2g+\max(n-1,0)$ |
| [Arithmetic genus two, one nonseparating node and two punctures](NodalCurve.lean) | 1 | 2 | 1 | 4 |

The calculations describe the graded pieces. They do not assume or prove
that the weight filtration splits over the rationals.

## Running the examples

From the repository root, run

```sh
lake build examples
lake env lean tests/CurveExamples.lean
```

The second command [prints the signatures and axioms](../tests/CurveExamples.lean).
To explore in Lean, start with

```lean
import examples.Gm
import examples.NodalCurve

open StackMHS.Examples

#check MultiplicativeGroup.cohomology
#check PuncturedCurve.weights
#check NodalCurve.genus_two
```

## The multiplicative group

[Gm.lean](Gm.lean) works with the Laurent polynomial scheme
$\mathbb G_m$ over $\mathbb C$. Its image in $\mathbb P^1$ is the overlap
of the two standard affine charts. The proof identifies the missing
points as $0$ and $\infty$. Their reduced $H_0$ has dimension one.
The positive loop in $\mathbb C^\times$ fixes the rational generator.

`MultiplicativeGroup.boundaryComparison` computes the top grade using the
boundary. `cohomology` and `cohomology_apply` identify the full group with
$\mathbb Q(-1)$ by evaluation on that loop. These results have no curve
or comparison hypotheses.

## A smooth curve with punctures

In [PuncturedCurve.lean](PuncturedCurve.lean), take a smooth projective
complex curve $X$ with path-connected complex points and a closed subscheme
$D$ with $n$ distinct complex points. The maps presenting $U=X\setminus D$
satisfy `SFT.TruePair`. The numerical result `PuncturedCurve.weights`
uses the topological genus convention $b_1(X)=2g$. The two isomorphisms
below require no genus input.

* `weightOneIso` identifies $\mathrm{Gr}^W_1 H^1(U)$ with $H^1(X)$.
  The projection from $H^1(X,D)$ is surjective because $H^1(D)=0$.
  Its kernel consists of connecting classes of type $(0,0)$.
  Applying duality gives the identification on ordinary cohomology.
* `boundaryIso` identifies $\mathrm{Gr}^W_2 H^1(U)$ with
  $\widetilde H_0(D;\mathbb Q)(-1)$ using the library's augmented
  boundary complex. For a nonempty set of punctures, the single relation
  on the cohomology side comes from constant functions on $X$.
  Zero or one puncture gives no weight-two class.

## A nonseparating node

In [NodalCurve.lean](NodalCurve.lean), the compact normalization $X$ has
genus one. Remove two points $D$ to obtain $U$. Two **other** points
$E=\{p,q\}$ in $U$ map to the same node of $C$. The dual graph has one
genus-one vertex, a self-loop and two legs.

| Graph feature | Grade of $H^1(C)$ | Lean isomorphism |
| --- | --- | --- |
| Self-loop | $\mathbb Q(0)$ | `NodalCurve.loopIso` |
| Genus-one vertex | $H^1(X)$ | `NodalCurve.vertexIso` |
| Two legs | $\widetilde H_0(D;\mathbb Q)(-1)$ | `NodalCurve.punctureIso` |

`NodalCurve.genus_two` applies to any such geometric normalization square.
It takes the proper map $\nu:U\to C$, the closed inclusions of the node
and the two branches, and the hypotheses of
[proper excision](../StackMHS/Hodge/Relative.lean). These require a unique
lift of field-valued points away from the node and that the inverse image
of the node is supported on $E$. The proof also uses path connectedness
of the normalization. It does not construct an individual plane equation
or derive the normalization from a local equation of a node.

Excision gives $H^1(C)\cong H^1(U,E)$. The relative exact sequence
identifies the kernel of $\nu^*$ with the functions on $E$ modulo constants.
The indicator of $p$ gives a nonzero class. The indicator of $q$ gives its
negative, proved in `NodalCurve.reverse`. This accounts for the weight-zero
line. The punctures remain in weight two, exactly as on the normalization.

## Proof dependencies

[FinitePair.lean](FinitePair.lean) re-exports the notation and earlier example names.
To use the results directly, import the corresponding library module.

* [ClassicalFirst](../StackMHS/Hodge/ClassicalFirst.lean) gives the three-grade
  dimension formula on singular cohomology and the type of the top grade.
* [FinitePair](../StackMHS/Boundary/FinitePair.lean) uses exactness on each
  weight step of the relative sequence. It also identifies the grade-one
  projection for a smooth projective ambient scheme.
* [OpenCurve](../StackMHS/Boundary/OpenCurve.lean) proves the two graded
  isomorphisms for the open complement.
* [PointExcision](../StackMHS/Boundary/PointExcision.lean) treats any finite
  fiber over a point. The two-branch sign calculation stays in the nodal example.

These modules use the library's
[scheme duality](../StackMHS/Duality/Relative.lean),
[component calculation](../StackMHS/Boundary/PairComponents.lean) and
[projective line and loop comparison](../StackMHS/Geometry/PD/Line.lean).
The last file is a port from OpenAI. See the
[source inventory](../docs/OpenAI.md) and the [mathematical references](../docs/MHS.md#references-and-checkpoints-for-comparison),
including Deligne's *Théorie de Hodge II* and *III*.
