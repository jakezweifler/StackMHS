module

import StackMHS.Hodge.SchemeDescent

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Descent

namespace StackMHS.Betti

#check @MHS.transport_eq_of_hom
#check @singularMHS
#check @smoothCechIso
#check @etaleCechIso
#check @cechTransfer_hom
#print axioms MHS.transport
#print axioms MHS.transport_trans
#print axioms MHS.transport_eq_of_hom
#print axioms MHS.Hom.transport
#print axioms singularMHS
#print axioms singularMHS_zero
#print axioms singularMHS_pure
#print axioms singularPull
#print axioms relativeMHS
#print axioms relativePull
#print axioms relativeDelta
#print axioms relativeProjection
#print axioms cechIso
#print axioms singularCechIso_hom
#print axioms smoothCechIso
#print axioms etaleCechIso
#print axioms cechTransfer_hom
#print axioms cechTransfer_refl
#print axioms cechTransfer_trans

noncomputable section

set_option linter.concreteInstances false

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    (p q : Arrow (SchFT K))

/-- The identity cover has the same H² in mixed Hodge structures. -/
example (A : SchFT K) :
    MHSCat.of (singularMHS s 2 A) ≅
      (simplicialFunctor s 2).obj (op (Arrow.mk (𝟙 A)).cechNerve) := by
  letI : Surjective (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Surjective (𝟙 A.X))
  letI : Etale (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Etale (𝟙 A.X))
  exact etaleCechIso s 2 (Arrow.mk (𝟙 A))

/-- A common target determines the cohomological pullback independently
of maps between two smooth covers. -/
example [Surjective p.hom.hom] [Smooth p.hom.hom]
    [Surjective q.hom.hom] [Smooth q.hom.hom]
    (a : p.right ≅ q.right) (f g : p ⟶ q) (hf : f.right = a.hom) (hg : g.right = a.hom) :
    (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      (simplicialFunctor s i).map (Arrow.mapCechNerve g).op := by
  have hp := SchemeDescent.an_localSections_smooth (Sp.pt s) p.hom
  have hq := SchemeDescent.an_localSections_smooth (Sp.pt s) q.hom
  exact (cechTransfer_hom s i p q hp hq a f hf).symm.trans
    (cechTransfer_hom s i p q hp hq a g hg)

end
end StackMHS.Betti
