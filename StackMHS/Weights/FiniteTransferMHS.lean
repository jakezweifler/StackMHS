module

public import StackMHS.Weights.FiniteTransferEdge
public import StackMHS.Weights.ProjectiveSimplicialPure

/-!
# The ungraded equalizer in mixed Hodge structures

The edge map is a morphism of mixed Hodge structures. Its universal
property follows from exactness on the underlying rational spaces,
so no Hodge compatibility of the auxiliary contracting homotopy is
needed. The comparison is natural for arbitrary simplicial maps between
the diagrams in question.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Betti StackMHS.Descent.SimplicialCell
open StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS.Weights.FiniteTransfer

open MHSCat Betti.FiniteTransfer

variable {K : Type} [Field K] (s : K →+* ℂ)
    {X Y : SimplicialObject (SchFT K)} (n : ℕ) (hY : Cartesian Y)

/-- Classes with the same pullbacks by the two faces. -/
abbrev matching (Y : SimplicialObject (SchFT K)) (n : ℕ) :=
  equalizer (facePull s Y n 0) (facePull s Y n 1)

include hY in
theorem vertex_mono : Mono (vertexRestriction s Y n) :=
  (MHSCat.mono_iff_injective _).mpr (vertex_injective (Sp.pt s) hY
    (show (n : ℤ) < (stableLevel 0 n : ℤ) by unfold stableLevel; omega))

include hY in
theorem vertex_exact_mhs :
    Function.Exact (hom (vertexRestriction s Y n)).toLinearMap
      (hom (facePull s Y n 0 - facePull s Y n 1)).toLinearMap := by
  rw [sub_eq_add_neg]
  have h := vertex_exact (Sp.pt s) hY
    (show (n : ℤ) < (stableLevel 0 n : ℤ) by unfold stableLevel; omega)
  unfold difference at h
  rw [sub_eq_add_neg] at h
  exact h

include hY in
theorem vertex_condition :
    vertexRestriction s Y n ≫ facePull s Y n 0 = vertexRestriction s Y n ≫ facePull s Y n 1 := by
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  exact (comp_eq_zero_iff _ _).mpr (vertex_exact_mhs s n hY).linearMap_comp_eq_zero

/-- The actual vertex restriction is the equalizer in mixed Hodge structures. -/
def vertex_isLimit : IsLimit (Fork.ofι (vertexRestriction s Y n) (vertex_condition s n hY)) := by
  let S := consecutive _ _ (vertex_exact_mhs s n hY)
  have hs : S.Exact := consecutive_exact _ _ (vertex_exact_mhs s n hY)
  have : Mono S.f := vertex_mono s n hY
  exact Preadditive.isLimitForkOfKernelFork (f := facePull s Y n 0)
    (g := facePull s Y n 1) hs.fIsKernel

/-- The ungraded stable cohomology is the equalizer. -/
def matchingIso : of (simplicialMHS s n Y) ≅ matching s Y n :=
  (vertex_isLimit s n hY).conePointUniqueUpToIso
    (limit.isLimit (parallelPair (facePull s Y n 0) (facePull s Y n 1)))

@[reassoc (attr := simp)]
theorem matchingIso_ι :
    (matchingIso s n hY).hom ≫ equalizer.ι (facePull s Y n 0) (facePull s Y n 1) =
      vertexRestriction s Y n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (vertex_isLimit s n hY)
    (limit.isLimit (parallelPair (facePull s Y n 0) (facePull s Y n 1))) WalkingParallelPair.zero

variable (f : X ⟶ Y)

theorem face_natural (j : Fin 2) :
    ofHom (schemePull s n (f.app (op ⦋0⦌))) ≫ facePull s X n j =
      facePull s Y n j ≫ ofHom (schemePull s n (f.app (op ⦋1⦌))) := by
  have e : X.δ j ≫ f.app (op ⦋0⦌) = f.app (op ⦋1⦌) ≫ Y.δ j :=
    f.naturality (SimplexCategory.δ j).op
  exact (singularPull_comp s n _ _).symm.trans
    ((congrArg (singularPull s n) e).trans (singularPull_comp s n _ _))

/-- Pullback on the equalizer is defined by the vertex morphism. -/
def matchingMap : matching s Y n ⟶ matching s X n :=
  equalizer.lift (equalizer.ι _ _ ≫ ofHom (schemePull s n (f.app (op ⦋0⦌)))) (by
    rw [Category.assoc, Category.assoc, face_natural, face_natural,
      equalizer.condition_assoc])

@[reassoc (attr := simp)]
theorem matchingMap_ι : matchingMap s n f ≫ equalizer.ι _ _ =
    equalizer.ι (facePull s Y n 0) (facePull s Y n 1) ≫ ofHom (schemePull s n (f.app (op ⦋0⦌))) :=
  equalizer.lift_ι _ _

@[reassoc]
theorem matchingIso_natural (hX : Cartesian X) :
    ofHom (simplicialPull s n f) ≫ (matchingIso s n hX).hom =
      (matchingIso s n hY).hom ≫ matchingMap s n f := by
  apply equalizer.hom_ext
  rw [Category.assoc, matchingIso_ι, vertexRestriction_natural, Category.assoc,
    matchingMap_ι, matchingIso_ι_assoc]

end StackMHS.Weights.FiniteTransfer
