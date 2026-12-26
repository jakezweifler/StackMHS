module

import StackMHS.Boundary.RelativeQuotientWeights

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS StackMHS.Betti StackMHS.SFTStack StackMHS.FiniteAction

universe w

variable {B : BigFppfSite.{0}} {G K : Type} [Group G] [Finite G] [Field K]
    (s : K →+* ℂ) (hS : B.Contains (Sp K))
    {U : SchFT K} [Nonempty (Compactification U)] (hU : B.Contains U.X)
    (a : G →* End U) {A : Compactification U} (r : A.Action a)
    (hA : B.Contains A.ambient.X) (hD : B.Contains A.boundary.X)

/-- The image in the ordinary quotient can be computed by any relative
ambient model, even if the boundary is singular. -/
theorem quotient_forget_via_open (i : ℤ) :
    stackToAmbient.{w} s i hS a r hA ≫
      (ordinary s i).map (stackMap.{w} hS hU hA a r.ambient (MonoidHom.id G)
        A.j (fun g => (r.comm g).symm)).op =
    stackForget.{w} s i hS hU a :=
  stackForget_eq.{w} s i hS hU a r hA

/-- Exactness at a Hodge step uses no added strictness or smoothness
assumption. -/
theorem quotient_hodge_exact (i p : ℤ) :
    Function.Exact ((MHSCat.hom (stackToAmbient.{w} s i hS a r hA)).hodgeMap p)
      ((MHSCat.hom ((ordinary s i).map
        (stackMap.{w} hS hD hA r.boundary r.ambient (MonoidHom.id G)
          A.inclusion r.boundary_comm).op)).hodgeMap p) :=
  ((stackCompactificationLongExact.{w} s hS a r hA hD).hodge p).mid i

variable [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]

/-- In degree two no smoothness of the boundary is needed to recover
weight zero from boundary degree one. -/
noncomputable def quotient_weight_zero_two :
    (MHSCat.weight 0).obj (H s 1 (stack.{w} hS hD r.boundary)) ≅
      (MHSCat.weight 0).obj (compactlySupported s 2 a) :=
  stackSupportWeightZeroIso.{w} s hS a r hA hD 1 (by decide)

variable [Smooth A.boundary.π] [IsQuasiProjective A.boundary.π]

include hS r hA hD in
theorem quotient_smooth_boundary_zero_two :
    (compactlySupported s 2 a).str.W 0 = ⊥ :=
  (stackSupport_two_weights s hS a r hA hD 1).1

#print axioms MHSCat.LongExact.weightLES
#print axioms MHSCat.LongExact.grWeightLES
#print axioms MHSCat.LongExact.projectionIso_ι
#print axioms MHSCat.LongExact.π_connectingQuotientIso
#print axioms MHSCat.LongExact.connectingWeightIso
#print axioms MHSCat.LongExact.topGradeIso_ι
#print axioms SFTStack.stackNegative
#print axioms MHSCat.weightTopIso_naturality
#print axioms stackToAmbient_restriction
#print axioms stackFromBoundary_restriction
#print axioms supportOpen_stackForget
#print axioms stackForget_stackFromBoundary
#print axioms stackCompactificationLongExact
#print axioms stackForget_eq
#print axioms supportOpen_stack_restrict
#print axioms stackTopGradeIso_ι
#print axioms stackSupportZeroIso_ι
#print axioms stackLowQuotientIso
#print axioms stackLowIso_hom
#print axioms stackSupportCokernelIso_π_ι
#print axioms stackSupportOneIso
#print axioms stackSupportWeightZeroIso
#print axioms stackSupport_two_weights
#print axioms stackSupportLowerGradeIso
#print axioms quotient_forget_via_open
#print axioms quotient_hodge_exact
#print axioms quotient_weight_zero_two
#print axioms quotient_smooth_boundary_zero_two
