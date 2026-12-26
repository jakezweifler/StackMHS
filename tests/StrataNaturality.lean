module

import StackMHS.Boundary.StrataNaturality
import StackMHS.Geometry.Mixed

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open OAI.NumberTheory.Transcendence

#check @ClosedFamily.Map
#check @ClosedFamily.Map.strata_naturality
#check @ClosedFamily.Map.lift_independence_homology
#check @ClosedFamily.Map.comparison_adjoint
#print axioms Branches.Hom.ordinaryMap_dual
#print axioms ClosedFamily.Map.branches_id
#print axioms ClosedFamily.Map.branches_comp
#print axioms ClosedFamily.Map.signedIso_naturality
#print axioms ClosedFamily.Map.strataChains_include
#print axioms ClosedFamily.Map.strataChains_id
#print axioms ClosedFamily.Map.strataChains_comp
#print axioms ClosedFamily.Map.dual_strataChains
#print axioms Cochain.initial_π
#print axioms Cochain.classOf_natural
#print axioms Cochain.window_natural
#print axioms ClosedFamily.Map.vertexClass_naturality
#print axioms ClosedFamily.Map.shiftIso_naturality
#print axioms ClosedFamily.Map.relativeZero_naturality
#print axioms ClosedFamily.Map.relativeOne_naturality
#print axioms ClosedFamily.Map.ordinary_naturality
#print axioms ClosedFamily.Map.reduced_naturality
#print axioms MHS.Hom.tateAdjoint_pair
#print axioms MHS.Hom.tateAdjoint_unique
#print axioms MHS.Hom.tateAdjoint_id
#print axioms MHS.Hom.tateAdjoint_comp
#print axioms MHS.Hom.tateAdjoint_of_isometry
#print axioms ClosedFamily.Map.weight_naturality
#print axioms ClosedFamily.Map.compact_naturality
#print axioms ClosedFamily.Map.strata_naturality
#print axioms ClosedFamily.Map.lift_independence
#print axioms ClosedFamily.Map.lift_independence_homology
#print axioms ClosedFamily.Map.comparison_naturality
#print axioms ClosedFamily.Map.comparison_adjoint

namespace StackMHS.Boundary.Tests

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K} (A : Compactification U)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] {ι : Type} [Finite ι]
  (D : ClosedFamily A.boundary ι) (sm : D.SmoothIntersections)

include sm in
/-- Any relabelling over the identity acts trivially on homology. -/
theorem relabel_identity (f : ClosedFamily.Map D D A.inclusion A.inclusion)
    (h : f.ambient = 𝟙 _) (k : ℤ) (hk : -1 ≤ k)
    (x : reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk) :
    HomologicalComplex.homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk) x = x := by
  have e : A.j ≫ f.ambient = 𝟙 U ≫ A.j := by rw [h]; simp
  have h' := f.lift_independence_homology s (𝟙 U) e sm sm
    (ClosedFamily.Map.id _ _) (by change A.j ≫ 𝟙 _ = 𝟙 _ ≫ A.j; simp) k hk x
  rw [ClosedFamily.Map.strataChains_id, HomologicalComplex.homologyMap_id] at h'
  exact h'

#check @relabel_identity
#print axioms relabel_identity

end StackMHS.Boundary.Tests
