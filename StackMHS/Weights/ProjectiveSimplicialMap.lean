module

public import StackMHS.Weights.ProjectiveSimplicial

/-!
# Natural highest-grade comparison in singular cohomology

For a simplicial scheme with proper levels, take the equalizer on the
actual singular cohomology of the first two levels. Naturality uses the
ungraded restriction to vertices, followed by the single-cell comparison.
If the vertex scheme is smooth projective, the kernel on ungraded
cohomology is exactly the penultimate weight.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) {X : SimplicialObject (SchFT K)}
    (Y : SimplicialObject (SchFT K)) (n : ℕ)

/-- Restriction to vertices on actual rational singular cohomology. -/
abbrev vertexRestriction :
    MHSCat.of (simplicialMHS s n Y) ⟶ MHSCat.of (schemeMHS s n (Y _⦋0⦌)) :=
  ((cellFunctor s n).map (inc Y (show 1 ≤ stableLevel 0 n + 1 by omega)).op ≫
    (cellFunctor s n).map (zeroIso Y).hom.op) ≫ (singleIso s n _).hom

theorem grWeight_vertexRestriction (w : ℤ) :
    (grWeight w).map (vertexRestriction s Y n) =
      gradedEdge s Y n w ≫ (grWeight w).map (singleIso s n (Y _⦋0⦌)).hom := by
  unfold vertexRestriction
  erw [Functor.map_comp, Functor.map_comp]
  rfl

@[reassoc]
theorem vertexRestriction_natural (f : X ⟶ Y) :
    ofHom (simplicialPull s n f) ≫ vertexRestriction s X n =
      vertexRestriction s Y n ≫ ofHom (schemePull s n (f.app (op ⦋0⦌))) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_grWeight_map_eq_zero
  intro w
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp,
    grWeight_vertexRestriction, grWeight_vertexRestriction, ← Category.assoc]
  have e := gradedEdge_naturality s Y n w f
  have d := singleIso_natural s n (f.app (op ⦋0⦌))
  exact (congrArg (· ≫ (grWeight w).map (singleIso s n (X _⦋0⦌)).hom) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (gradedEdge s Y n w ≫ ·)
      (((grWeight w).map_comp _ _).symm.trans
        ((congrArg (grWeight w).map d).trans ((grWeight w).map_comp _ _)))).trans
      (Category.assoc _ _ _).symm))

/-- The equalizer on the two actual singular groups. -/
abbrev properMatching := equalizer (schemeTopPull s n (Y.δ (0 : Fin 2))) (schemeTopPull s n (Y.δ (1 : Fin 2)))

def compareTopFaces :
    parallelPair (gradedFace s Y n n 0) (gradedFace s Y n n 1) ≅
      parallelPair (schemeTopPull s n (Y.δ (0 : Fin 2))) (schemeTopPull s n (Y.δ (1 : Fin 2))) := by
  refine parallelPairIso _ _ _ _ ((grWeight n).mapIso (singleIso s n (Y _⦋0⦌)))
    ((grWeight n).mapIso (singleIso s n (Y _⦋1⦌))) ?_ ?_
  · exact ((grWeight n).map_comp _ _).symm.trans
      ((congrArg (grWeight n).map (singleIso_natural s n (Y.δ (0 : Fin 2)))).trans ((grWeight n).map_comp _ _))
  · exact ((grWeight n).map_comp _ _).symm.trans
      ((congrArg (grWeight n).map (singleIso_natural s n (Y.δ (1 : Fin 2)))).trans ((grWeight n).map_comp _ _))

variable (hY : ∀ p : ℕ, IsProper (Y _⦋p⦌).π)

/-- The natural comparison with the singular equalizer. -/
def properMatchingIso :
    (grWeight n).obj (of (simplicialMHS s n Y)) ≅ properMatching s Y n :=
  properTopGrWeightIso s Y hY n ≪≫ HasLimit.isoOfNatIso (compareTopFaces s Y n)

@[reassoc]
theorem properMatchingIso_ι :
    (properMatchingIso s Y n hY).hom ≫ equalizer.ι _ _ =
      (grWeight n).map (vertexRestriction s Y n) := by
  rw [grWeight_vertexRestriction, properMatchingIso, Iso.trans_hom, Category.assoc]
  have e := HasLimit.isoOfNatIso_hom_π (compareTopFaces s Y n) WalkingParallelPair.zero
  exact (congrArg ((properTopGrWeightIso s Y hY n).hom ≫ ·) e).trans
    (properTopGrWeightIso_hom_ι_assoc s Y hY n _)

include hY in
theorem mono_grade_vertexRestriction :
    Mono ((grWeight n).map (vertexRestriction s Y n)) := by
  rw [← properMatchingIso_ι s Y n hY]
  infer_instance

/-- Naturality under any simplicial morphism, after the monomorphism
from the target equalizer to the cohomology of vertices. -/
@[reassoc]
theorem properMatchingIso_natural (f : X ⟶ Y) (hX : ∀ p : ℕ, IsProper (X _⦋p⦌).π) :
    (grWeight n).map (ofHom (simplicialPull s n f)) ≫
        (properMatchingIso s X n hX).hom ≫ equalizer.ι _ _ =
      (properMatchingIso s Y n hY).hom ≫ equalizer.ι _ _ ≫
        schemeTopPull s n (f.app (op ⦋0⦌)) := by
  rw [properMatchingIso_ι, properMatchingIso_ι_assoc, ← Functor.map_comp,
    vertexRestriction_natural, Functor.map_comp]

include hY

/-- Composing with a smooth projective detector of the vertices computes
the kernel of the simplicial cohomology map exactly. -/
theorem proper_vertex_kernel_of_mono {T : SchFT K} [Smooth T.π] [IsProjective T.π]
    (p : T ⟶ Y _⦋0⦌) (hp : Mono (schemeTopPull s n p)) :
    LinearMap.ker (hom (vertexRestriction s Y n ≫ ofHom (schemePull s n p))).toLinearMap =
      (simplicialMHS s n Y).W (n - 1 : ℤ) := by
  have hi : Mono ((grWeight n).map (vertexRestriction s Y n ≫ ofHom (schemePull s n p))) := by
    rw [Functor.map_comp]
    have := mono_grade_vertexRestriction s Y n hY
    exact mono_comp _ _
  exact MHS.Hom.ker_eq_weight_of_top_injective _ _
    (proper_upper s Y hY n) ((scheme_pure s n T).below _ (by omega))
    ((MHSCat.mono_iff_injective _).mp hi)

/-- When only the vertex scheme is smooth projective, Wₙ₋₁ is exactly
the kernel of restriction to vertices. -/
theorem proper_vertex_kernel [Smooth (Y _⦋0⦌).π] [IsProjective (Y _⦋0⦌).π] :
    LinearMap.ker (hom (vertexRestriction s Y n)).toLinearMap =
      (simplicialMHS s n Y).W (n - 1 : ℤ) :=
  MHS.Hom.ker_eq_weight_of_top_injective _ _
    (proper_upper s Y hY n) ((scheme_pure s n _).below _ (by omega))
    ((MHSCat.mono_iff_injective _).mp (mono_grade_vertexRestriction s Y n hY))

end StackMHS.Weights.SimplicialTower
