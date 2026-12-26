module

import StackMHS.Hodge.FiniteActionMap

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS StackMHS.Betti StackMHS.FiniteAction StackMHS.GroupoidBetti

variable {K G H : Type} [Field K] [Group G] [Finite G] [Group H] [Finite H]
    (s : K →+* ℂ) (i : ℤ) {X : SchFT K} (a : G →* End X) (φ : H →* G)

/-- Restriction of a group action induces the identity on the ambient
singular class when evaluated in the Stacks groupoid model. -/
theorem groupoid_restriction (x : cohomology s i (groupoid a)) :
    (MHSCat.hom (invariantsIso s i (a.comp φ)).hom
      (MHSCat.hom (pull s i (FiniteAction.hom (a.comp φ) a φ (𝟙 X) (fun _ => by simp))) x)).val =
      (MHSCat.hom (invariantsIso s i a).hom x).val := by
  rw [invariantsIso_pull, singularPull_id]
  rfl

#print axioms FiniteAction.arrowPieces
#print axioms FiniteAction.mapArrows_comp
#print axioms FiniteAction.hom
#print axioms FiniteAction.hom_comp
#print axioms FiniteAction.hom_square
#print axioms FiniteAction.simplex_map
#print axioms FiniteAction.presentationMap_comp
#print axioms FiniteAction.nerveIso_natural
#print axioms cohomologyIso_naturality
#print axioms invariantsIso_naturality
#print axioms viaPresentation_naturality
#print axioms groupoid_restriction
