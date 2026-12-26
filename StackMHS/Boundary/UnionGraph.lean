module

public import StackMHS.Boundary.CochainQuotient
public import StackMHS.Boundary.Union
public import StackMHS.Boundary.PairComparison

/-!
# The graph computes relative weight zero

For the pair (X,Z) with Z a union of two closed strata, compute the three
possible cohomology groups of the augmented incidence complex. A vertex
cocycle determines a singular class on Z. An edge function determines a
class via Mayer–Vietoris. In each case we then apply the actual connecting
map of the pair. All degree shifts and maps are explicit, including in
reduced degree −1.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] {Z X : SchFT K} (C : BinaryClosedCover Z)
  [Geo.Mixed] (s : K →+* ℂ) (u : Z ⟶ X)

section Terms

/-- The augmentation cocycles are the kernel of restriction to Z. -/
theorem ambient_cycles (x : (C.branches s u).cochains.X 0) :
    (C.branches s u).cochains.d 0 1 x = 0 ↔
      C.ambient s u x ∈ LinearMap.range (LinearMap.ker (pullH ℚ (u.an (Sp.pt s)) 0)).subtype := by
  rw [Submodule.range_subtype, LinearMap.mem_ker, ← (C.vertices s u).injective.eq_iff,
    C.d_zero, map_zero, ← (C.restrict_injective s).eq_iff
      (a := pullH ℚ (u.an (Sp.pt s)) 0 (C.ambient s u x)), map_zero]

/-- A pair of vertex classes lies in the kernel of incidence precisely
when it restricts from a global class on the union. -/
theorem vertex_cycles (x : (C.branches s u).cochains.X 1) :
    (C.branches s u).cochains.d 1 2 x = 0 ↔
      C.vertices s u x ∈ LinearMap.range (C.restrict s 0).toLinearMap := by
  rw [← (C.edges s u).injective.eq_iff, C.d_one, map_zero]
  exact (C.exact_restrict_difference s 0) _

omit [Geo.Mixed] in
/-- All edge cochains are cocycles. -/
theorem edge_cycles (x : (C.branches s u).cochains.X 2) :
    (C.branches s u).cochains.d 2 3 x = 0 ↔
      C.edges s u x ∈ LinearMap.range (LinearMap.id : H0 s C.overlap →ₗ[ℚ] H0 s C.overlap) :=
  ⟨fun _ => ⟨C.edges s u x, rfl⟩, fun _ => (C.graph s u).higher_zero 0 _⟩

/-- Degree zero of the augmented graph. -/
def graphZero :
    (C.branches s u).cochains.homology 0 ≃ₗ[ℚ] (relativeMHS s 0 u).W 0 :=
  (Cochain.initial _ (C.ambient s u) _ (Submodule.subtype_injective _)
    (C.ambient_cycles s u)).trans (SmoothPair.zeroEquiv s u).symm

/-- Class of a degree-zero function on Z, restricted to both pieces. -/
def vertexClass :
    H0 s Z →ₗ[ℚ] (C.branches s u).cochains.homology 1 :=
  Cochain.classOf _ 0 (C.vertices s u) _ (C.restrict_injective s) (C.vertex_cycles s u)

/-- Class of a degree-zero function on the overlap, with the orientation
from the left piece to the right. -/
def edgeClass :
    H0 s C.overlap →ₗ[ℚ] (C.branches s u).cochains.homology 2 :=
  Cochain.classOf _ 1 (C.edges s u) LinearMap.id Function.injective_id (C.edge_cycles s u)

theorem vertexClass_surjective : Function.Surjective (C.vertexClass s u) :=
  Cochain.classOf_surjective _ 0 _ _ _ _

omit [Geo.Mixed] in
theorem edgeClass_surjective : Function.Surjective (C.edgeClass s u) :=
  Cochain.classOf_surjective _ 1 _ _ _ _

theorem vertexClass_ker :
    LinearMap.ker (C.vertexClass s u) = LinearMap.range (pullH ℚ (u.an (Sp.pt s)) 0) :=
  Cochain.classOf_ker _ 0 (C.vertices s u) _ _ _ (C.ambient s u) _ (C.d_zero s u)

theorem edgeClass_ker :
    LinearMap.ker (C.edgeClass s u) = LinearMap.range (C.difference s 0).toLinearMap :=
  Cochain.classOf_ker _ 1 (C.edges s u) LinearMap.id _ _ (C.vertices s u) _ (C.d_one s u)

end Terms

variable [Smooth X.π] [IsQuasiProjective X.π]

/-- The vertex quotient maps isomorphically onto W₀ of the pair in degree one. -/
def graphOne :
    (C.branches s u).cochains.homology 1 ≃ₗ[ℚ] (relativeMHS s 1 u).W 0 :=
  (Cochain.quotient _ 0 (C.vertices s u) _ (C.restrict_injective s) (C.vertex_cycles s u)
    (C.ambient s u) (pullH ℚ (u.an (Sp.pt s)) 0) (C.d_zero s u)).trans
      (SmoothPair.oneEquiv s u)

@[simp] theorem graphOne_vertexClass (x : H0 s Z) :
    (C.graphOne s u (C.vertexClass s u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  rw [graphOne, vertexClass, LinearEquiv.trans_apply,
    Cochain.quotient_classOf, SmoothPair.oneEquiv_apply, SmoothPair.delta_apply]

variable [IsQuasiProjective Z.π] [Smooth C.left.π] [Smooth C.right.π]

/-- The edge quotient maps isomorphically onto W₀ of the pair in degree two.
No smoothness of the overlap is needed for this identification. -/
def graphTwo :
    (C.branches s u).cochains.homology 2 ≃ₗ[ℚ] (relativeMHS s 2 u).W 0 :=
  (Cochain.quotient _ 1 (C.edges s u) LinearMap.id Function.injective_id (C.edge_cycles s u)
    (C.vertices s u) (C.difference s 0).toLinearMap (C.d_one s u)).trans
      ((C.unionOneEquiv s).trans (shiftWeightZero s u 1 2 rfl (by decide)))

/-- Evaluation on an edge function is given by the two connecting maps
in their geometric order. -/
@[simp] theorem graphTwo_edgeClass (x : H0 s C.overlap) :
    (C.graphTwo s u (C.edgeClass s u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (1 : ℤ) + 1 = 2 by rfl) (C.connecting s 0 rfl x) := by
  rw [graphTwo, edgeClass, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Cochain.quotient_classOf, unionOneEquiv_apply, shiftWeightZero_apply, edgeDelta_apply]

variable [Smooth C.overlap.π]

/-- The entire augmented signed complex computes relative weight zero. -/
def graphEquiv (n : ℕ) :
    (C.branches s u).cochains.homology n ≃ₗ[ℚ] (relativeMHS s n u).W 0 := by
  match n with
  | 0 => exact C.graphZero s u
  | 1 => exact C.graphOne s u
  | 2 => exact C.graphTwo s u
  | n + 3 =>
    refine LinearEquiv.ofLinearMap 0 0 ?_ ?_
    · apply LinearMap.ext
      intro x
      exact Subtype.ext (Eq.symm ((C.relative_higher_bot s u (n + 3 : ℕ) (by omega)).le x.property))
    · apply LinearMap.ext
      intro x
      exact ((C.graph s u).higher_homology_zero n x).symm

/-- Passage from ordered alternating cochains to the duals of signed chains. -/
def weightZeroEquiv (n : ℕ) :
    (dualComplex (C.branches s u).chains).homology n ≃ₗ[ℚ] (relativeMHS s n u).W 0 :=
  (HomologicalComplex.homologyMapIso (C.branches s u).dualIso n).toLinearEquiv.trans
    (C.graphEquiv s u n)

/-- Reduced degree k corresponds to relative degree k + 1. -/
def reducedWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (C.branches s u).chains k hk ≃ₗ[ℚ] (relativeMHS s (k + 1) u).W 0 :=
  (C.weightZeroEquiv s u (augmentedDegree k hk)).trans
    (SmoothPair.reindex s u (augmentedDegree_cast k hk))

/-- The reduced cohomology class represented by an edge function. -/
def reducedEdge : H0 s C.overlap →ₗ[ℚ] reducedCohomology (C.branches s u).chains 1 (by decide) :=
  (HomologicalComplex.homologyMap (C.branches s u).dualIso.inv 2).hom.comp (C.edgeClass s u)

/-- An edge function maps to the class obtained by the two connecting maps. -/
@[simp] theorem reducedWeightZeroEquiv_edge (x : H0 s C.overlap) :
    (C.reducedWeightZeroEquiv s u 1 (by decide) (C.reducedEdge s u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (1 : ℤ) + 1 = 2 by rfl) (C.connecting s 0 rfl x) := by
  let e := (C.branches s u).dualIso
  change (C.graphTwo s u (HomologicalComplex.homologyMap e.hom 2
    (HomologicalComplex.homologyMap e.inv 2 (C.edgeClass s u x)))).val = _
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
  exact C.graphTwo_edgeClass s u x

/-- The reduced cohomology class represented by simultaneous restrictions. -/
def reducedVertex : H0 s Z →ₗ[ℚ] reducedCohomology (C.branches s u).chains 0 (by decide) :=
  (HomologicalComplex.homologyMap (C.branches s u).dualIso.inv 1).hom.comp (C.vertexClass s u)

/-- A vertex cocycle maps to the actual relative connecting class. -/
@[simp] theorem reducedWeightZeroEquiv_vertex (x : H0 s Z) :
    (C.reducedWeightZeroEquiv s u 0 (by decide) (C.reducedVertex s u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  let e := (C.branches s u).dualIso
  change (C.graphOne s u (HomologicalComplex.homologyMap e.hom 1
    (HomologicalComplex.homologyMap e.inv 1 (C.vertexClass s u x)))).val = _
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
  exact C.graphOne_vertexClass s u x

end StackMHS.Boundary.BinaryClosedCover
