module

public import StackMHS.Boundary.AtlasComparison
public import StackMHS.Hodge.EtaleSimplicialSmooth

/-!
# Normal crossings boundary comparison in weight zero

We only need smoothness of the atlas and separated finite-type object
and arrow schemes. Properness of the stack is not used to compute the
relative group for this fixed compactification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas
open Betti Descent.Groupoid

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- Positive-degree W₀ vanishes on each row, diagonals included. -/
theorem rows_vanish (j q : ℕ) (hq : 0 < q) :
    (simplicialMHS (RingHom.id ℂ) q (A.resolution _⦋j⦌)).W 0 = ⊥ := by
  have : Smooth ((A.resolution _⦋j⦌) _⦋0⦌).π := A.smooth_resolution _ _
  have : Etale ((A.resolution _⦋j⦌).δ (0 : Fin 2)).hom :=
    A.etale_resolution _ (SimplexCategory.δ (0 : Fin 2)).op
  have : Etale ((A.resolution _⦋j⦌).δ (1 : Fin 2)).hom :=
    A.etale_resolution _ (SimplexCategory.δ (1 : Fin 2)).op
  exact EtaleSimplicial.weightZero_of_smooth (RingHom.id ℂ) (A.resolution _⦋j⦌)
    (A.resolution_faces (op ⦋j⦌)) q hq

variable [Smooth A.groupoid.objects.hom]

theorem ambient_vanish (q : ℕ) (hq : 0 < q) :
    (simplicialMHS (RingHom.id ℂ) q A.ambient).W 0 = ⊥ := by
  have : Smooth (objects A.groupoid).π := ‹Smooth A.groupoid.objects.hom›
  have : Smooth (A.ambient _⦋0⦌).π := by
    rw [← (objectsIso A.groupoid).hom.over]
    infer_instance
  have : Etale (A.ambient.δ (0 : Fin 2)).hom :=
    A.ambient_etale (SimplexCategory.δ (0 : Fin 2)).op
  have : Etale (A.ambient.δ (1 : Fin 2)).hom :=
    A.ambient_etale (SimplexCategory.δ (1 : Fin 2)).op
  exact EtaleSimplicial.weightZero_of_smooth (RingHom.id ℂ) A.ambient
    (face_square A.groupoid) q hq


/-- The actual signed augmented chain calculation in degree n. -/
def weightZeroEquiv (n : ℕ) :
    (dualComplex A.boundary.chains).homology n ≃ₗ[ℚ] (A.relative n).str.W 0 :=
  A.comparisonOfVanishing A.ambient_vanish A.rows_vanish n

/-- Weight zero of relative cohomology, in the reduced grading. -/
def reducedWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology A.boundary.chains k hk ≃ₗ[ℚ] (A.relative (k+1)).str.W 0 :=
  (A.weightZeroEquiv (augmentedDegree k hk)).trans (A.reindex (augmentedDegree_cast k hk))

/-- The canonical inclusion of boundary cohomology into the relative Betti group. -/
def injection (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology A.boundary.chains k hk →ₗ[ℚ] A.relative (k+1) :=
  ((A.relative (k+1)).str.W 0).subtype.comp (A.reducedWeightZeroEquiv k hk).toLinearMap

theorem injection_injective (k : ℤ) (hk : -1 ≤ k) : Function.Injective (A.injection k hk) :=
  Subtype.val_injective.comp (A.reducedWeightZeroEquiv k hk).injective

theorem range_injection (k : ℤ) (hk : -1 ≤ k) :
    LinearMap.range (A.injection k hk) = (A.relative (k+1)).str.W 0 := by
  rw [injection, LinearMap.range_comp, LinearMap.range_eq_top.mpr
    (A.reducedWeightZeroEquiv k hk).surjective, Submodule.map_top, Submodule.range_subtype]

end StackMHS.Boundary.NCAtlas
