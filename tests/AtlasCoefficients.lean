module

import StackMHS.Boundary.AtlasCoefficients

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Boundary NCAtlas
open scoped Simplicial

#check fullLevel
#check fullPull
#check fullPull_comp
#check fullPull_augmentation
#check fullPull_face
#check fullPull_simplex
#check powerIso_fullPull
#check coefficients
#check coefficients_augmentation
#check coefficients_faces
#check signedRowIso
#check quasiIso_signedRow

#print axioms fullPull_id
#print axioms fullPull_comp
#print axioms fullPull_augmentation
#print axioms fullPull_face
#print axioms fullPull_simplex
#print axioms powerIso_fullPull
#print axioms coefficients
#print axioms coefficients_map
#print axioms coefficients_augmentation
#print axioms coefficients_faces
#print axioms signedRowIso
#print axioms quasiIso_signedRow

variable {K : Type} [Field K] (A : NCAtlas (Sp K)) [IsSFT A.groupoid.objects.hom]
    [IsSFT A.groupoid.arrows.hom] (s : K →+* ℂ) (q : ℤ)

/-- The signed comparison directly uses the actual ambient cohomology and normalization. -/
example : (A.coefficients s q).ordinary.d 0 1 =
    (Betti.simplicialFunctor s q).map (A.toAmbient (op ⦋0⦌)).op := by
  rw [HodgeCoefficientDiagram.ordinary_d, coefficients_augmentation]
  rfl

example (n : ℕ) :
    (A.signedRowIso s q n).hom =
      HomologicalComplex.homologyMap (A.coefficients s q).inclusion n := rfl
