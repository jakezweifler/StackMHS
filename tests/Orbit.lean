module

import StackMHS.Boundary.OrbitWeights

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Boundary

universe w

noncomputable section

#check @NCAtlas.openOrbit
#check @NCAtlas.orbitStackPull
#check @NCAtlas.orbitCohomology
#check @NCAtlas.orbitBoundary
#check @NCAtlas.orbitBoundary_ker
#check @NCAtlas.orbitBoundary_topIso

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))

-- No pure dimension, properness of the chart or supplied descent hypothesis.
example (n : ℕ) : HsingQ A.openOrbit n ≃ₗ[ℚ]
    SFTStack.H (RingHom.id ℂ) n (A.interiorStack.{w} hS) :=
  A.orbitCohomology hS hp n

-- Use the actual map, also for the augmented degree −1.
example {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (z : reducedHomology A.boundary.chains (-1) le_rfl) :
    ∃ x : HsingQ A.openOrbit (2*d),
      A.orbitBoundary hS hp hd (-1) le_rfl (n := 2*d) (by omega) x = z :=
  A.orbitBoundary_surjective hS hp hd (-1) le_rfl (n := 2*d) (by omega) z

#print axioms OrbitComparison.invariantPull_qiso
#print axioms OrbitComparison.interior_qiso
#print axioms NCAtlas.orbitStackPull_bijective
#print axioms NCAtlas.orbitCohomology
#print axioms NCAtlas.orbitCohomology_apply
#print axioms NCAtlas.finite_orbit
#print axioms NCAtlas.orbitIso
#print axioms NCAtlas.orbitIso_apply
#print axioms NCAtlas.orbitBoundary_surjective
#print axioms NCAtlas.orbitBoundary_ker
#print axioms NCAtlas.orbitBoundary_topIso
