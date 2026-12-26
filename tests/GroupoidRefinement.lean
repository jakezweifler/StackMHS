module

import StackMHS.Hodge.GroupoidRestriction

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS Descent.Groupoid GroupoidBetti

#check @refinementIso
#check @restrictionModelIso
#check @compareRestrictions_trans
#print axioms isIso_pull
#print axioms refinementIso
#print axioms refinementIso_comp
#print axioms restrictionModelIso_hom
#print axioms restrictionIso
#print axioms compareRestrictions_self
#print axioms compareRestrictions_symm
#print axioms compareRestrictions_trans

/-- The comparison in every weight and Hodge level is induced by actual
pullback, even if the base groupoid is not smooth. -/
example {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {U : Over (Sp K)} [IsSFT U.hom]
    (p : U ⟶ G.objects) [Smooth p.left] [Surjective p.left]
    (D : AlgebraicGeometry.GroupoidScheme.Restriction G p) :
    IsIso (pull s i D.hom) :=
  (restrictionModelIso_hom s i G p D) ▸ (restrictionModelIso s i G p D).isIso_hom
