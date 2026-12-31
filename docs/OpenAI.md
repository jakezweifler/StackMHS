# OpenAI source and dependency index

This is the source audit for the [StackMHS roadmap](MHS.md). The full ports and the geometric proof graphs use [openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence). The project there uses Lean 4.34.1, mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and `autoImplicit := false`. The [classical singular cochains](#classical-singular-cohomology) use a second revision. Both sets of sources are adapted locally to Lean 4.36.0. The upstream Lake project is not a dependency.

## Port provenance

[PORTS.tsv](PORTS.tsv) lists each complete file taken directly from the pinned source. It records the upstream path, its SHA-256 digest, the corresponding local file, and whether the body matches byte for byte after rewriting sibling imports. Each header names the commit, original path, license and modifications. For example, `Groups/Hodge/Strict.lean` now imports `StackMHS.Hodge.Deligne.Split`. The original [Apache 2.0 license](../licenses/OpenAI-math-Apache-2.0.txt) is a byte-for-byte copy of upstream `lean/LICENSE`. The inventory contains 876 complete ports. The three recursive graphs below account for 874 distinct modules. `Geo.Deligne.WeightBounds` and `Geo.Deligne.WeightComparison` supply two further weight results. After import translation 664 bodies match exactly and 212 have local changes. The [geometry](../tests/Geometry.lean), [Poincaré](../tests/Poincare.lean) and [filtered duality](../tests/FilteredDuality.lean) tests check the assembly and application theorems.

To reproduce the inventory, place a checkout of the pinned upstream revision at `.lake/research/openai-math` and run these commands from StackMHS with Python 3.9 or newer. [check_ports.py](../scripts/check_ports.py) also verifies the per-file notices, checks closure under the recorded direct dependencies, and compares the license.

```sh
python3 scripts/check_ports.py .lake/research/openai-math/lean > .lake/research/ports.tsv
cmp docs/PORTS.tsv .lake/research/ports.tsv
```

The large Stacks quotient API also defines `CategoryTheory.MorphismProperty.prod_map_mem` and `AlgebraicGeometry.exists_isClosedImmersion_affineSpace`. In [Proj/Projective](../StackMHS/Geometry/Proj/Projective.lean) we renamed the ported lemmas to `prod_map_mem_of_baseChange` and `exists_isClosedImmersion_affineSpace_of_locallyOfFiniteType`. The proofs are unchanged. The corresponding names in [VeryAmple](../StackMHS/Geometry/Proj/VeryAmple.lean) and [Resolution/Main](../StackMHS/Geometry/Resolution/Main.lean) were updated. The presentation atlas imports also define `CategoryTheory.IsPullback.of_prod_snd_with_id` in Stacks' Representable.Bootstrap.Stability. The port adds the suffix `_of_finiteLimits` to this helper and its one use in the same module, preserving the proof. The imports for separated DM stacks add `AlgebraicGeometry.Scheme.Hom.appLE_congr_hom` from Stacks' Pushout.FlatSectionsDescent. The local [AppLE](../StackMHS/Geometry/Proj/AppLE.lean) helper and the use in [Chart](../StackMHS/Geometry/Proj/Chart.lean) now use the suffix `_eq`, with both proofs retained. These changes allow the comparison theorem and the pinned quotient API to be imported together.

Important changes beyond imports and headers include the new bundled `CategoryTheory.End`, the rename to `FreeAddCommGroup`, the new mathlib polynomial representation, and discrimination-tree changes in real quantifier elimination. Assumptions such as `[AnRegular]` are supplied by separately compiled proofs. In the modules that precede these proofs, file-local linter settings allow these explicit conditional theorems. See each header for the exact changes.

### Partial reuse by file

The [876 complete ports](PORTS.tsv) are counted separately. The first three
rows record 26 additional local files using OpenAI's transcendence development.
Four more use the singular cochain sources below, for 30 partial adaptations
from OpenAI in total. Each file credits the relevant code, proof or method. Some follow
an argument with different definitions and proofs. The list excludes
ordinary imports and applications of library theorems.

| Source and use | Local files |
| --- | --- |
| OpenAI · proof steps from `GeometricPeriodFields.lean` | [Betti/Excision](../StackMHS/Betti/Excision.lean), [Betti/Finiteness](../StackMHS/Betti/Finiteness.lean), [Betti/SheafComparison](../StackMHS/Betti/SheafComparison.lean), [Duality/Assembly](../StackMHS/Duality/Assembly.lean), [Duality/Kunneth](../StackMHS/Duality/Kunneth.lean), [Geometry/AnalyticInputs](../StackMHS/Geometry/AnalyticInputs.lean), [Geometry/Compactification](../StackMHS/Geometry/Compactification.lean), [Geometry/Comparison](../StackMHS/Geometry/Comparison.lean), [Geometry/LogComparison](../StackMHS/Geometry/LogComparison.lean), [Geometry/LogInputs](../StackMHS/Geometry/LogInputs.lean), [Geometry/LogPurity](../StackMHS/Geometry/LogPurity.lean), [Geometry/Mixed](../StackMHS/Geometry/Mixed.lean) |
| OpenAI · other partial adaptations | [Duality/Character](../StackMHS/Duality/Character.lean), [Duality/DeligneGauge](../StackMHS/Duality/DeligneGauge.lean), [Hodge/Biproduct](../StackMHS/Hodge/Biproduct.lean), [Hodge/Dual](../StackMHS/Hodge/Dual.lean), [Hodge/Subquotient](../StackMHS/Hodge/Subquotient.lean), [Weights/ProjectiveChart](../StackMHS/Weights/ProjectiveChart.lean) |
| OpenAI · adapted arguments and methods | [Descent/LocalSections](../StackMHS/Descent/LocalSections.lean), [Descent/Truncation](../StackMHS/Descent/Truncation.lean), [Duality/EtaleTracePoints](../StackMHS/Duality/EtaleTracePoints.lean), [Duality/OpenPDPoint](../StackMHS/Duality/OpenPDPoint.lean), [Duality/OpenPDZones](../StackMHS/Duality/OpenPDZones.lean), [Hodge/BettiComparison](../StackMHS/Hodge/BettiComparison.lean), [Hodge/Tensor](../StackMHS/Hodge/Tensor.lean), [Weights/SpectralObjectCellSimplicialPiece](../StackMHS/Weights/SpectralObjectCellSimplicialPiece.lean) |
| OpenAI · [classical singular cohomology](#classical-singular-cohomology) | [Basic](../StackMHS/Betti/Classical/Basic.lean), [Evaluation](../StackMHS/Betti/Classical/Evaluation.lean), [Functor](../StackMHS/Betti/Classical/Functor.lean), [Pullback](../StackMHS/Betti/Classical/Pullback.lean) |
| AxiomMath/Stacks · adapted arguments | [Descent/EtaleAtlasRelation](../StackMHS/Descent/EtaleAtlasRelation.lean), [Geometry/EtaleAtlasShrink](../StackMHS/Geometry/EtaleAtlasShrink.lean), [Geometry/ProperOrbitDiagonal](../StackMHS/Geometry/ProperOrbitDiagonal.lean), [Geometry/ProperOrbitProjection](../StackMHS/Geometry/ProperOrbitProjection.lean), [Geometry/ProperOrbitQuotient](../StackMHS/Geometry/ProperOrbitQuotient.lean) |
| AxiomMath/Stacks · related diagonal proof for comparison | [Boundary/OrderedRepeatsLocus](../StackMHS/Boundary/OrderedRepeatsLocus.lean) |
| mathlib · equalizer argument | [Geometry/Compactified](../StackMHS/Geometry/Compactified.lean) |
| Earlier work in `jakezweifler/moduli-of-curves` · boundary constructions | [Boundary/NormalCrossings](../StackMHS/Boundary/NormalCrossings.lean), [Boundary/Ordered](../StackMHS/Boundary/Ordered.lean) |

### Classical singular cohomology

These four adaptations use [OpenAI, `openai/math`, revision
`0364b3e06d1c3b91010358658966a9ae79491f15`](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/Cohomology/Singular).
Paths in this table are relative to `lean/OAI/AlgebraicTopology/Cohomology/Singular/`.
The [upstream license](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/LICENSE)
is identical to the [included Apache 2.0 text](../licenses/OpenAI-math-Apache-2.0.txt).

| Local module in `StackMHS/Betti/Classical/` | Upstream files | Scope of adaptation |
| --- | --- | --- |
| [Basic](../StackMHS/Betti/Classical/Basic.lean) | `Basic.lean` | Cochains in the opposite category and their cohomology. Generalized universes and added the rational specialization. |
| [Evaluation](../StackMHS/Betti/Classical/Evaluation.lean) | `Coefficients.lean`, `Formulas.lean`, `ContinuousFormulas.lean` | Cochains as functions and the face formulas. Combined selected results and generalized universes. |
| [Functor](../StackMHS/Betti/Classical/Functor.lean) | `Functor.lean` | Pullback functors, identities and composition, with generalized universes. |
| [Pullback](../StackMHS/Betti/Classical/Pullback.lean) | `Formulas.lean`, `ContinuousFormulas.lean` | Selected the pullback formulas on simplices and continuous maps, with generalized universes. |

With the second checkout in `.lake/research/openai-singular`, the following
also checks the five source digests and the four adaptation headers. Only
complete ports are written to the tabular output.

```sh
python3 scripts/check_ports.py .lake/research/openai-math/lean \
  --singular-root .lake/research/openai-singular/lean > .lake/research/ports.tsv
cmp docs/PORTS.tsv .lake/research/ports.tsv
```

### Local comparison proofs

The comparison of the two singular models and the orbit argument originated
in the author's [moduli-of-curves](https://github.com/jakezweifler/moduli-of-curves)
working tree. These sources were local drafts at the time of transfer.
File headers record the original paths under `Moduli/Nonvanishing/Betti/`
and the Git blob IDs of those drafts. The IDs identify contents, without
requiring a published revision of that project.

* `Singular.lean` and `Evaluation.lean` already adapted OpenAI's cochain code.
  The first two rows above include this work. [Simplex](../StackMHS/Betti/Classical/Simplex.lean),
  [Quotient](../StackMHS/Betti/Classical/Quotient.lean) and
  [Comparison](../StackMHS/Betti/Classical/Comparison.lean) compare simplex
  coordinates, cycle quotients and cohomology. [Classes](../StackMHS/Betti/Classical/Classes.lean)
  and [Naturality](../StackMHS/Betti/Classical/Naturality.lean) prove that
  pullbacks correspond. [Sheaf](../StackMHS/Betti/Classical/Sheaf.lean) and
  [Hodge/Classical](../StackMHS/Hodge/Classical.lean) connect the comparisons
  to the previously ported sheaf construction and scheme filtrations.
* [Betti/Orbit/Pullback](../StackMHS/Betti/Orbit/Pullback.lean) adapts
  `OrbitPullback.lean`. Seven files from `Descent/` retain their filenames in
  [Betti/Orbit](../StackMHS/Betti/Orbit). They are
  [Contraction](../StackMHS/Betti/Orbit/Contraction.lean),
  [FixedGerms](../StackMHS/Betti/Orbit/FixedGerms.lean),
  [Interior](../StackMHS/Betti/Orbit/Interior.lean),
  [Linearization](../StackMHS/Betti/Orbit/Linearization.lean),
  [LocalToGlobal](../StackMHS/Betti/Orbit/LocalToGlobal.lean),
  [OrbitRegular](../StackMHS/Betti/Orbit/OrbitRegular.lean) and
  [Patch](../StackMHS/Betti/Orbit/Patch.lean).
* [AtlasOrbit](../StackMHS/Boundary/AtlasOrbit.lean)
  combines `StackComparison.lean` and `OrbitDescent.lean`, using the library's
  interior groupoid and `SFTStack.H` in any stack universe.
  [OrbitWeights](../StackMHS/Boundary/OrbitWeights.lean) transports the
  mixed Hodge structure and boundary quotient. See the
  [proof guide](MHS.md#classical-cohomology-and-orbit-spaces) for the
  hypotheses and mathematical references.

### Adaptations and proof extracts

* [Subquotient](../StackMHS/Hodge/Subquotient.lean), [Biproduct](../StackMHS/Hodge/Biproduct.lean) and [Dual](../StackMHS/Hodge/Dual.lean) adapt the MHS sections of `Groups/Hodge/Sub`, `Sum` and `Dual` to rational subspaces, product spaces and linear duals. The upstream `Groups/Hodge/Defs` uses coordinates and Hodge torus actions. We avoid dependence on the matrix frame, period and representation infrastructure. `Groups/RSys/WeightDefs.PureWeight` also concerns a torus action. Purity here is a single jump of the rational weight filtration.
* [Finiteness](../StackMHS/Betti/Finiteness.lean) takes just the five proof applications at lines 382–404 of `Proofs/GeometricPeriodFields.lean`. [BettiComparison](../StackMHS/Hodge/BettiComparison.lean) generalizes the proof of `barB_castB` in `Geo/Deligne/Mixed.lean` and proves the comparison with the coordinate-free complexification.
* [SheafComparison](../StackMHS/Betti/SheafComparison.lean), [Excision](../StackMHS/Betti/Excision.lean), [Compactification](../StackMHS/Geometry/Compactification.lean) and [AnalyticInputs](../StackMHS/Geometry/AnalyticInputs.lean) extract further applications from the same assembly file. Each header lists the exact original lines. They publish theorems and register instances for proposition classes. Ordinary propositions such as the punctured polydisc calculation are passed explicitly.

* [LogInputs](../StackMHS/Geometry/LogInputs.lean), [LogComparison](../StackMHS/Geometry/LogComparison.lean), [LogPurity](../StackMHS/Geometry/LogPurity.lean), [Comparison](../StackMHS/Geometry/Comparison.lean) and [Mixed](../StackMHS/Geometry/Mixed.lean) finish the extraction of the 28 applications below. These files preserve the arguments and exact line references. Only modules on the path to the stated geometric results are required. The original file continues to the theory of period fields, which is outside the scope of this library.
* [MixedLog](../StackMHS/Hodge/Deligne/MixedLog.lean) keeps the original construction and analytic argument. Lean 4.36 exhausted the kernel budget comparing the derived sections of a restricted filtered theory with evaluation of its hypercohomology on a diagram. We first compare dependent pairs of coefficient systems and inclusions, then use heterogeneous equality for the natural transformations. We compare the two unit maps on plot spaces before reindexing them over good pairs. This preserves the public statement and removes the need for an enlarged heartbeat budget.

## The geometric comparison and its import graph

The [upstream assembly](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L887-L891) constructs `Geo.Mixed.assembled` from `Geo.HodgeComparison.assembled` and `Analytic.LogPurity.assembled`. The table follows just the transitive applications of `.assembled` in this proof. It lists 28 results in prerequisite order and links to the 24 distinct implementation modules. All names here omit `OAI.NumberTheory.Transcendence.` and the suffix `.assembled`. The implementing theorem is the result name followed by `.assemblyStep`, except for `Effective.DNF.assemblyStepQE` and `SnPair.assemblyStepResidue`. A dash means no further assembled input in the recipe. Each implementation may depend on extensive imported proofs.

| Result | Implementation module and line | Assembled inputs |
| --- | --- | --- |
| `Analytic.FilteredComparison` | [`Geo.Analytic.Dolbeault` L188](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Analytic/Dolbeault.lean#L188) | — |
| `LogSch.DivisorFacts` | [`Geo.Log.DivisorProof` L111](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Log/DivisorProof.lean#L111) | — |
| `SnPair.ResidueFacts` | [`Geo.Log.ResidueProof` L259](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Log/ResidueProof.lean#L259) | `LogSch.DivisorFacts` |
| `Analytic.Punctured.Calculation` | [`Geo.Analytic.PuncturedProof` L273](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Analytic/PuncturedProof.lean#L273) | — |
| `Analytic.LogPurity` | [`Geo.Kahler.LogPurityProof` L175](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Kahler/LogPurityProof.lean#L175) | `Analytic.FilteredComparison`, `LogSch.DivisorFacts`, `SnPair.ResidueFacts`, `Analytic.Punctured.Calculation` |
| `QC.CohFinite` | [`Geo.QC.Projective` L187](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/QC/Projective.lean#L187) | — |
| `LogFam.EvalFacts` | [`Geo.Log.EvalProof` L57](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Log/EvalProof.lean#L57) | `QC.CohFinite` |
| `Analytic.RungeVanishing` | [`Geo.Analytic.RungeVanishing` L170](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Analytic/RungeVanishing.lean#L170) | — |
| `QC.GAGA` | [`Geo.QC.GAGAProof` L242](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/QC/GAGAProof.lean#L242) | `Analytic.RungeVanishing` |
| `Geo.LogOpenComparison` | [`Geo.Log.OpenProof` L152](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Log/OpenProof.lean#L152) | `LogSch.DivisorFacts` |
| `Geo.LogComparison` | [`Geo.Log.ComparisonProof` L102](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Log/ComparisonProof.lean#L102) | `LogSch.DivisorFacts`, `LogFam.EvalFacts`, `QC.GAGA`, `Geo.LogOpenComparison` |
| `Resolution` | [`Geo.Resolution.Main` L162](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Resolution/Main.lean#L162) | — |
| `Effective.EffQE` | [`Eff.QE` L240](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Eff/QE.lean#L240) | — |
| `Geo.SA.QE` | [`Eff.DNF` L568](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Eff/DNF.lean#L568) | `Effective.EffQE` |
| `Geo.SATopology` | [`Geo.SA.TopologyStep` L238](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/SA/TopologyStep.lean#L238) | `Geo.SA.QE` |
| `Betti.AnRegular` | [`Geo.Betti.AnRegularProof` L15](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Betti/AnRegularProof.lean#L15) | `Geo.SATopology` |
| `TopSite.LocalSlice` | [`Geo.QC.DirectImage` L499](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/QC/DirectImage.lean#L499) | — |
| `BettiExcision` | [`Deep.Artin.BettiProof` L197](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Deep/Artin/BettiProof.lean#L197) | `Betti.AnRegular`, `TopSite.LocalSlice` |
| `Deligne.RatioBlowup` | [`Geo.Deligne.GeometryAssembly` L18](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/GeometryAssembly.lean#L18) | — |
| `SnPair.ProjectiveInputs` | [`Geo.Deligne.GeometryAssembly` L21](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/GeometryAssembly.lean#L21) | — |
| `Deligne.ValDensity` | [`Geo.Deligne.Density` L213](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/Density.lean#L213) | `Resolution`, `SnPair.ProjectiveInputs` |
| `Geo.DRComparison` | [`Geo.Deligne.BuildComparison` L109](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/BuildComparison.lean#L109) | `Analytic.LogPurity`, `Geo.LogComparison`, `Resolution`, `Betti.AnRegular`, `BettiExcision`, `TopSite.LocalSlice`, `Deligne.RatioBlowup`, `Deligne.ValDensity` |
| `ZigComparison` | [`Deep.Artin.BettiProof` L212](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Deep/Artin/BettiProof.lean#L212) | `Betti.AnRegular` |
| `Cell.HBFinite` | [`Lefschetz.HBFiniteProof` L73](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Lefschetz/HBFiniteProof.lean#L73) | `Betti.AnRegular` |
| `Geo.Comparison` | [`Geo.Deligne.PeriodOps` L40](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/PeriodOps.lean#L40) | `Geo.DRComparison`, `ZigComparison`, `Cell.HBFinite` |
| `Geo.AnalyticFiltered` | [`Geo.Deligne.BuildComparison` L117](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/BuildComparison.lean#L117) | `Analytic.LogPurity`, `Geo.LogComparison`, `Geo.Comparison`, `Deligne.RatioBlowup`, `Deligne.ValDensity` |
| `Geo.HodgeComparison` | [`Geo.Deligne.MixedAssembly` L80](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/MixedAssembly.lean#L80) | `Geo.AnalyticFiltered`, `Analytic.LogPurity` |
| `Geo.Mixed` | [`Geo.Deligne.MixedAssembly` L193](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/MixedAssembly.lean#L193) | `Geo.HodgeComparison`, `Analytic.LogPurity` |

[OpenAI-imports.tsv](OpenAI-imports.tsv) records the second graph, the exact recursive closure of those implementation modules in the pinned source. Each row is a module followed by its space-separated **direct** imports, tab-delimited. Internal names omit the same prefix. Rows are in prerequisite order, with `Init` omitted. The 750 OpenAI files have 2,187 direct import entries, comprising 1,654 internal edges, 524 references to 369 distinct mathlib modules, and 9 Lean imports. All 369 mathlib paths exist at the StackMHS pin. File presence does not guarantee API compatibility. The proof aggregator itself is deliberately excluded because it imports unrelated arguments. This counts module dependencies, without asserting that every declaration is necessary.

| Target | Upstream modules including the target | Status |
| --- | ---: | --- |
| Groups.Hodge.Strict | 4 | Ported |
| Groups.Hodge.Tensor | 5 | Ported in addition to the 750-module geometry graph |
| Geo.Deligne.MixedTower, MixedOpposed, MixedComplex taken separately | 6, 8, 19 | Ported |
| Geo.Point.SFT | 2 | Ported |
| Lefschetz.HBFinite | 20 | Interface and conditional consequences ported |
| Geo.Betti.Wrapper | 38 | Ported, including single objects, pairs and the unit |
| Lefschetz.HBFiniteProof | 70 | Ported, AnRegular proved |
| Cell.HBFinite.assembled | 134 | Proved and audited from all five steps |
| Geo.Deligne.Weight | 127 | Ported for the construction of W |
| Geo.Deligne.Mixed | 281 | The class and consequences depend on comparisons |
| Geo.Deligne.MixedAssembly | 364 | Last two proof steps |
| Geo.Deligne.BuildComparison | 367 | Earlier analytic and de Rham steps |
| Geo.Mixed.assembled | 750 | [Proved and registered](../StackMHS/Geometry/Mixed.lean) from all 28 steps |

The counts overlap. The 38-module wrapper closure and 20-module finiteness interface together contain 39 files. The 19-file mixed-complex closure already contains `OpposedDefs` and overlaps Betti on several `Cx` files. Re-run the [header walker](../scripts/OpenAIImports.lean) from StackMHS with a local copy of the pinned upstream Lean directory under ignored research storage. Only the imported files are needed for a smaller query. The full query requires all sources in the table's transitive closure.

```sh
root=.lake/research/openai-math/lean
lean --run scripts/OpenAIImports.lean "$root" Groups.Hodge.Tensor
lean --run scripts/OpenAIImports.lean "$root" \
  Deep.Artin.BettiProof Eff.DNF Eff.QE Geo.Analytic.Dolbeault \
  Geo.Analytic.PuncturedProof Geo.Analytic.RungeVanishing Geo.Betti.AnRegularProof \
  Geo.Deligne.BuildComparison Geo.Deligne.Density Geo.Deligne.GeometryAssembly \
  Geo.Deligne.MixedAssembly Geo.Deligne.PeriodOps Geo.Kahler.LogPurityProof \
  Geo.Log.ComparisonProof Geo.Log.DivisorProof Geo.Log.EvalProof Geo.Log.OpenProof \
  Geo.Log.ResidueProof Geo.QC.DirectImage Geo.QC.GAGAProof Geo.QC.Projective \
  Geo.Resolution.Main Geo.SA.TopologyStep Lefschetz.HBFiniteProof \
  > .lake/research/replayed.tsv
cmp docs/OpenAI-imports.tsv .lake/research/replayed.tsv
```

For a new port, trace its own closure, check existing mathlib and local declarations, take the exact upstream files, change local imports and document every deviation. Keep the OpenAI namespace consistent. Importing a second copy of declarations from the original project would create collisions. Check statements and typeclass arguments separately from axiom audits. In particular, a compiled lemma using `[Cell.HBFinite]` or `[Geo.Mixed]` leaves those geometric theorems outstanding.

## Poincaré duality and its Hodge compatibility

The [rational import graph](Poincare-imports.tsv) has 188 modules and 336 internal edges. At the preceding StackMHS revision `263abc6`, 130 of these modules were available and 58 were new. [Assembly](../StackMHS/Duality/Assembly.lean) extracts [lines 830–848](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L830-L848). The steps establish purity, trace purity, products with supports and Poincaré duality. The last proposition supplies the preceding ones as parent instances. [CompactPair](../StackMHS/Geometry/PD/CompactPair.lean) analytifies the open and closed complement of a proper pair. [Poincare](../StackMHS/Duality/Poincare.lean) applies `CompactPair.isInverse`, `TensorProduct.IsInverse.isPerfPair` and `CompactPair.dualPair_relPullH` directly. The rational argument uses no Hodge property of the pairing.

The [additional import graph for the filtered pairing](PoincareMHS-imports.tsv) has 433 modules and 928 internal edges. It overlaps the previous ports in 368 files, including `Groups.Hodge.Tensor`. The 65 new files include the following inputs.

* [Kunneth](../StackMHS/Duality/Kunneth.lean) extracts [lines 850–853](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L850-L853). The proof uses the assembled Betti regularity theorem. [MixedCross](../StackMHS/Hodge/Deligne/MixedCross.lean) proves compatibility of the cross product with W, F and its conjugate.
* [GraphClass](../StackMHS/Geometry/PD/GraphClass.lean) computes the character of the diagonal via its lift to the graph support and the Thom class. [DualB](../StackMHS/Geometry/PD/DualB.lean) passes from that eigenvalue to the pairing and proves compatibility with extension of scalars. These are the two inputs used in [SupportGauge.dualPairB_actB](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/PD/SupportGauge.lean#L39-L42). Applying them directly avoids the larger `Geo.PD.Perfect` import.
* [DeligneGauge](../StackMHS/Duality/DeligneGauge.lean) adapts the splitting action of `Groups/Hodge/Action.lean` and the passage to complexifications in `Deep/Leading/Strengthening.lean`. [Character](../StackMHS/Duality/Character.lean) adapts the one-dimensional argument in `MixedTate/AV/XWeight.lean` for the type of H¹ of the multiplicative group. These are partial adaptations. [Orthogonality](../StackMHS/Duality/Orthogonality.lean), [CellPairing](../StackMHS/Duality/CellPairing.lean) and [Filtered](../StackMHS/Duality/Filtered.lean) connect these results to the rational filtrations and the compact-support object of StackMHS.

Lean 4.36 changes include explicit imports for continuous linear product equivalences and flatness, set membership in `Normal`, a set comprehension in `Zone`, a shorter simplification in `ZonePurity` and renamed free group, continuity and exponential lemmas. As in the comparison port, modules before assembly may carry explicit instance hypotheses.

Replay both graphs in prerequisite order from the pinned source.

```sh
root=.lake/research/openai-math/lean
lean --run scripts/OpenAIImports.lean "$root" \
  Geo.Betti.PD Geo.Betti.ZonePD Geo.Betti.ZonePurity Geo.Betti.ZoneSupport \
  Geo.Betti.ZoneTrace Geo.PD.CompactPair > .lake/research/poincare.tsv
cmp docs/Poincare-imports.tsv .lake/research/poincare.tsv
lean --run scripts/OpenAIImports.lean "$root" \
  Geo.PD.GraphClass Geo.Betti.KunBProof Geo.Deligne.MixedCross \
  > .lake/research/poincare-mhs.tsv
cmp docs/PoincareMHS-imports.tsv .lake/research/poincare-mhs.tsv
```
