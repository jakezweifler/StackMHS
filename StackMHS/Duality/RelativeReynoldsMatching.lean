module

public import StackMHS.Duality.RelativeReynoldsProjector
public import StackMHS.Duality.RelativeReynoldsFive

/-!
# Relative cohomology as the equalizer of face maps

Apply the two diagram chases to the actual simplicial and singular cone
sequences. The vertex restriction is a split injection in MHSCat and its
image consists precisely of classes fixed by normalized transfer.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Betti.FiniteTransfer StackMHS.MHSCat
open scoped Simplicial

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {X : Pair K} (h : CartesianMap X) (hX : Cartesian X.right)

include h hX in
theorem vertex_injective : Function.Injective (hom (vertex s i X)).toLinearMap := by
  have e : i - 1 + 1 = i := by omega
  let t := cartesian_left h hX
  let u := (levels X _⦋0⦌).hom
  exact injective_of_projector
    ((restriction s (i-1)).app (op X)) ((connecting s (i-1) e).app (op X))
    ((projection s i).app (op X))
    (ofHom (singularPull s (i-1) u)) (ofHom (relativeDelta s (i-1) u e))
    (ofHom (relativeProjection s i u))
    (absoluteVertex s (i-1) X.right) (absoluteVertex s (i-1) X.left)
    (vertex s i X) (absoluteVertex s i X.right)
    (absProjector s (i-1) hX) (absProjector s (i-1) t)
    (exact_right s _ X e) (exact_left s _ X e) (relative_exact s (i-1) u e).2.1
    (absoluteVertex_natural s _ _ X.hom) (connecting_vertex s _ X e)
    (vertex_projection s i X).symm (absProjector_natural s (i-1) t hX X.hom (face_square h 0))
    (absoluteVertex_projector s _ t) (absProjector_lift s _ hX)
    (absoluteVertex_injective s _ t) (absoluteVertex_injective s _ hX)

theorem vertex_lift (z : (relativeFunctor s i).obj (op (levels X _⦋0⦌))) :
    ∃ x, hom (vertex s i X) x = hom (relProjector s i h hX) z := by
  have e : i - 1 + 1 = i := by omega
  let t := cartesian_left h hX
  let u := (levels X _⦋0⦌).hom
  exact lift_of_projector
    ((connecting s (i-1) e).app (op X)) ((projection s i).app (op X))
    ((restriction s i).app (op X))
    (ofHom (relativeDelta s (i-1) u e)) (ofHom (relativeProjection s i u))
    (ofHom (singularPull s i u))
    (absoluteVertex s (i-1) X.left) (vertex s i X)
    (absoluteVertex s i X.right) (absoluteVertex s i X.left)
    (absProjector s (i-1) t) (relProjector s i h hX) (absProjector s i hX)
    ((longExact s X).mid i) (relative_exact s (i-1) u e).2.2
    (relative_exact s i u rfl).1 (connecting_vertex s _ X e)
    (vertex_projection s i X).symm (absoluteVertex_natural s _ _ X.hom)
    (delta_relProjector s _ h hX e) (relProjector_projection s i h hX).symm
    (vertex_relProjector s i h hX) (relProjector_idempotent s i h hX)
    (absProjector_lift s _ t) (absProjector_lift s _ hX)
    (absoluteVertex_injective s _ t) z

abbrev faceMap (X : Pair K) (j : Fin 2) :=
  (relativeFunctor s i).map ((levels X).δ j).op

include h hX in
theorem vertex_exact :
    Function.Exact (hom (vertex s i X)).toLinearMap
      (hom (faceMap s i X 0 - faceMap s i X 1)).toLinearMap := by
  intro z
  rw [sub_eq_add_neg]
  change (hom (faceMap s i X 0)).toLinearMap z + -(hom (faceMap s i X 1)).toLinearMap z = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := vertex_lift s i h hX z
    refine ⟨y, hy.trans ?_⟩
    change (hom (relTransfer s i h hX 0)).toLinearMap
      ((hom (faceMap s i X 1)).toLinearMap z) = z
    rw [← hz]
    exact congrArg (fun f => hom f z) (relTransfer_leftInverse s i h hX)
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f => hom f y) (vertex_condition s i X)

include h hX in
theorem vertex_mono : Mono (vertex s i X) :=
  (MHSCat.mono_iff_injective _).mpr (vertex_injective s i h hX)

def vertexIsLimit :
    IsLimit (Fork.ofι (vertex s i X) (vertex_condition s i X)) := by
  let S := consecutive _ _ (vertex_exact s i h hX)
  have hs : S.Exact := consecutive_exact _ _ (vertex_exact s i h hX)
  have : Mono S.f := vertex_mono s i h hX
  exact Preadditive.isLimitForkOfKernelFork (f := faceMap s i X 0)
    (g := faceMap s i X 1) hs.fIsKernel

/-- Average an arbitrary class on the vertex pair and descend it. -/
def vertexRetraction :
    (relativeFunctor s i).obj (op (levels X _⦋0⦌)) ⟶ (cohomology s i).obj (op X) :=
  (vertexIsLimit s i h hX).lift (Fork.ofι (relProjector s i h hX)
    (relProjector_invariant s i h hX))

@[reassoc] theorem vertexRetraction_vertex :
    vertexRetraction s i h hX ≫ vertex s i X = relProjector s i h hX :=
  (vertexIsLimit s i h hX).fac (Fork.ofι (relProjector s i h hX)
    (relProjector_invariant s i h hX)) WalkingParallelPair.zero

@[reassoc] theorem vertex_vertexRetraction :
    vertex s i X ≫ vertexRetraction s i h hX = 𝟙 _ := by
  have := vertex_mono s i h hX
  rw [← cancel_mono (vertex s i X), Category.assoc, vertexRetraction_vertex,
    vertex_relProjector, Category.id_comp]

end StackMHS.Betti.SimplicialPair
