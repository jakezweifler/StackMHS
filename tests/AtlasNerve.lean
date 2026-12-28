module

import StackMHS.Boundary.AtlasCharts
import StackMHS.Boundary.FiniteClosedDescentMHS
import StackMHS.Hodge.SimplicialPairExact

open CategoryTheory AlgebraicGeometry Opposite StackMHS StackMHS.Boundary
open NCAtlas StackMHS.Betti
open scoped Simplicial

#check @Ordered.divisorDiagram
#check @NCAtlas.pair
#check @NCAtlas.resolution
#check @NCAtlas.resolution_faces
#print axioms Ordered.smooth_divisorDiagram
#print axioms Ordered.proper_divisorDiagram
#print axioms normalization_ext
#print axioms coverMap_unique
#print axioms Descent.Groupoid.etale_map
#print axioms comap_ideal
#print axioms ideal_nc
#print axioms pair
#print axioms normalization
#print axioms closed_cartesian
#print axioms toAmbient_cartesian
#print axioms finite_toAmbient
#print axioms smooth_resolution
#print axioms etale_resolution
#print axioms resolution_faces
#print axioms objectsPower_map
#print axioms objectsPower_proj
#print axioms arrowsPower_source
#print axioms arrowsPower_target

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

-- The normalization resolution computes the cohomology of the actual closed subspace.
noncomputable example (s : K →+* ℂ) (i : ℤ) :
    (simplicialFunctor s i).obj (op A.closed) ≅
      (bisimplicialFunctor s i).obj (op A.resolution) :=
  FiniteClosedDescent.rowsIso s i A.normalization ≪≫
    (transposeIso s i (A.normalization ⋙ SimplicialObject.cechNerve)).symm

example [PerfectField K] (i p : SimplexCategoryᵒᵖ) :
    Smooth ((A.resolution.obj p).obj i).π := A.smooth_resolution p i

-- The signed cochain complex on every atlas chart, including its ambient term.
noncomputable example (i : SimplexCategoryᵒᵖ) (s : K →+* ℂ) (q : ℤ) :
    CochainComplex MHSCat ℕ := ((A.strata i).geometricRow s q).cochains
