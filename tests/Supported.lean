import StackMHS.Weights.SupportedKernel

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

-- X need not be proper for injectivity. D need not be smooth.
example {D X : SchFT K} [IsProper D.π] (z : D ⟶ X) :
    Function.Injective ((relativeProjection s i z).grWeightMap i) :=
  relativeProjection_grWeight_injective s i z

-- Allow an arbitrary scheme structure on the complement.
example {U : SchFT K} [Nonempty (Compactification U)] (A : ProperPair U)
    [Smooth A.ambient.π] [IsProjective A.ambient.π] :
    (MHSCat.grWeight i).obj (compactSupport s i U) ≅
      MHSCat.of (schemePull s i A.inclusion).kernel :=
  compactSupportTopKernelIso s i A

#check @relativeProjection_grWeight_injective
#check @relativeGrKernelIso
#check @relativeProjection_ker
#check @relativeTopKernelIso
#check @compactSupportGrKernelIso
#check @compactSupportTopKernelIso
#check @compactSupportTopι_natural
#print axioms MHS.Hom.exactKernelIso
#print axioms MHS.Hom.ker_eq_weight_of_exact
#print axioms MHS.Hom.grWeight_injective_of_exact
#print axioms MHS.Hom.descendGrade
#print axioms MHS.Hom.descendGrade_injective
#print axioms MHS.Hom.descendGrade_exact
#print axioms MHS.Hom.topKernelIso
#print axioms MHS.Hom.topKernelIso_ι
#print axioms MHSCat.topGrade_natural
#print axioms relativeProjection_grWeight_injective
#print axioms relativeGrKernelIso
#print axioms relativeGrKernelIso_ι
#print axioms relativeProjection_ker
#print axioms relativeTopKernelIso
#print axioms relativeTopι_projection
#print axioms relativeTopι_natural
#print axioms compactSupportGrKernelIso
#print axioms compactSupportTopKernelIso
#print axioms compactSupportTopKernelIso_ι
#print axioms compactSupportTopι_natural
