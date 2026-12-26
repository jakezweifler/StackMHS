module

import StackMHS.Hodge.Presentation

open AlgebraicGeometry Stacks.Groupoids CategoryTheory
open StackMHS StackMHS.Descent.Groupoid

#check @Presentation.map_eq_of_twoIso
#check @Presentation.map_isIso_of_morita
#check @GroupoidBetti.moritaIso
#check @Presentation.localizedOp_unique
#check @Presentation.localized_map
#check @Presentation.compare_trans
#print axioms Presentation.map_eq_of_twoIso
#print axioms Presentation.project_eq_of_twoIso
#print axioms Presentation.map_isIso_of_morita
#print axioms Presentation.isIso_project_of_morita
#print axioms GroupoidBetti.pull_eq_of_twoIso
#print axioms GroupoidBetti.isIso_pull_of_section
#print axioms GroupoidBetti.moritaIso
#print axioms Presentation.inverts
#print axioms Presentation.localizedOp_fac
#print axioms Presentation.localizedOp_unique
#print axioms Presentation.localized_map
#print axioms Presentation.pullback_id
#print axioms Presentation.pullback_comp
#print axioms Presentation.compare_trans

namespace StackMHS.Presentation

/-- A span with one leg a refinement acts by pullback followed by
the inverse of the comparison on that leg. -/
example {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {P Q R : Presentation (Sp K)}
    (a : R ⟶ P) (b : R ⟶ Q) (ha : refinements _ a) :
    letI := isIso_project a ha
    pullback s i (inv ((Presentation.project _).map a) ≫ (Presentation.project _).map b) ≫
        GroupoidBetti.pull s i (hom a) = GroupoidBetti.pull s i (hom b) := by
  have := isIso_project a ha
  rw [← pullback_project, ← pullback_comp, IsIso.hom_inv_id_assoc, pullback_project]

end StackMHS.Presentation
