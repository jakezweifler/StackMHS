module

import StackMHS.Boundary.ClosedDescentMHS

/-! Finite closed descent over arbitrary bases, and its MHS realization. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialBetti

#check @CartKernel.primitive
#check @ClosedCover.extend
#check @BinaryClosedCover.ofIdeals
#check @BinaryClosedCover.joint_primitive
#check @ClosedCover.acyclic
#check @ClosedFamily.primitive
#check @ClosedFamily.cechEquiv
#check @ClosedFamily.singularIso
#check @ClosedFamily.componentEquiv
#check @ClosedFamily.componentEquiv_naturality
#print axioms CartKernel.primitive
#print axioms ClosedCover.res_zero_iff
#print axioms ClosedCover.extend
#print axioms BinaryClosedCover.ofClosed
#print axioms BinaryClosedCover.glue
#print axioms BinaryClosedCover.joint_primitive
#print axioms ClosedCover.adjusted
#print axioms ClosedCover.step
#print axioms ClosedCover.acyclic
#print axioms ClosedCover.primitive
#print axioms ClosedFamily.summand_cover
#print axioms ClosedFamily.simplex_summand
#print axioms ClosedFamily.res_zero
#print axioms ClosedFamily.primitive
#print axioms ClosedCover.edge_zero
#print axioms ClosedFamily.edgeKernelAcyclic
#print axioms ClosedFamily.bijective_comparison
#print axioms ClosedFamily.cechEquiv
#print axioms ClosedFamily.schemeIso
#print axioms ClosedFamily.singularIso
#print axioms ClosedFamily.singularIso_hom
#print axioms ClosedFamily.singularIso_naturality
#print axioms ClosedFamily.componentEquiv
#print axioms ClosedFamily.componentEquiv_naturality

noncomputable section

variable {S : Scheme.{0}} {Z : SFT S} (s : S.pt ℂ)

/-- Three closed strata. Integral coefficients suffice already for descent. -/
example (D : ClosedFamily Z (Fin 3)) : cohom ℤ (Z.pt s) 2 ≃ₗ[ℤ] HB s ℤ D.arrow.cechNerve 2 :=
  D.cechEquiv s ℤ 2

/-- The same comparison applies to the empty family on the empty scheme. -/
example (D : ClosedFamily Z Empty) : cohom ℚ (Z.pt s) 0 ≃ₗ[ℚ] HB s ℚ D.arrow.cechNerve 0 :=
  D.cechEquiv s ℚ 0

/-- A finite closed cover of a singular base induces actual descent in MHSCat. -/
example {K : Type} [Field K] [Geo.Mixed] {B : SchFT K} (D : ClosedFamily B (Fin 4))
    (t : K →+* ℂ) (n : ℤ) :
    MHSCat.of (singularMHS t n B) ≅ (simplicialFunctor t n).obj (Opposite.op D.arrow.cechNerve) :=
  D.singularIso t n
