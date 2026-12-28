import StackMHS.Geometry.ProperOrbitAtlas

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Descent StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

#check Groupoid.isProperMap_endpoints
#check Groupoid.exists_compact_orbit_cover
#check Groupoid.locallyCompactSpace_pt
#check AtlasRelation.proper_endpoints
#check AtlasRelation.compactSpace_orbit
#check DMStack.exists_properOrbitModel
#check DMStack.exists_compact_orbit_cover

#print axioms Groupoid.target_etale_of_source
#print axioms Groupoid.isLocalHomeomorph_source
#print axioms Groupoid.isLocalHomeomorph_target
#print axioms Groupoid.isProperMap_endpoints
#print axioms Groupoid.orbit_eq_iff
#print axioms Groupoid.isOpenQuotientMap_orbit
#print axioms Groupoid.t2Space_orbit
#print axioms Groupoid.exists_compact_orbit_cover
#print axioms Groupoid.locallyCompactSpace_pt
#print axioms Groupoid.exists_orbit_enumeration
#print axioms Groupoid.compactSpace_orbit_of_tuples
#print axioms Groupoid.incidence_of_enumeration
#print axioms AtlasRelation.exists_closed_projection
#print axioms AtlasRelation.exists_arrow_of_chartPoints_eq
#print axioms AtlasRelation.proper_endpoints
#print axioms AtlasRelation.compactSpace_orbit
#print axioms DMStack.exists_properOrbitModel
#print axioms DMStack.exists_compact_orbit_cover
#print axioms Groupoid.isPullback_endpoints
#print axioms Groupoid.universallyClosed_endpoints_iff
#print axioms Groupoid.proper_endpoints_iff
#print axioms Groupoid.orbitHomeomorph
#print axioms SchemeModel.proper_endpoints_iff
#print axioms SchemeModel.nonempty_orbitHomeomorph
#check DMStack.properOrbitModel
#print axioms DMStack.properOrbitModel

universe w

example {B : BigFppfSite.{0}} {hS : B.Contains (Sp ℂ)}
    (X : AlgebraicStacks.{0,w} B (Sp ℂ) hS)
    (hdm : IsDeligneMumfordStack.{0,w} B (Sp ℂ) hS X.val.val)
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS (structureMorphism B (Sp ℂ) hS X)) :
    ∃ D : SchemeModel X.val,
      let G := D.schemes.derealization
      Etale (source G).hom ∧ AlgebraicGeometry.IsProper (endpoints G).hom ∧
      CompactSpace (Orbit G (Sp.pt (RingHom.id ℂ))) ∧
      T2Space (Orbit G (Sp.pt (RingHom.id ℂ))) := by
  let Y := DMStack.ofStack X hp.2.1 hdm hp.1
  obtain ⟨D, _, _, he, hpr, hc, _⟩ := DMStack.exists_properOrbitModel Y hp
  exact ⟨D, he, hpr, hc, t2Space_orbit D.schemes.derealization _⟩

#check StackQuotient.isDeligneMumford
#check StackQuotient.properOrbit
#check Boundary.NCAtlas.properOrbit
#print axioms StackQuotient.isDeligneMumford
#print axioms StackQuotient.properOrbit
#print axioms Boundary.NCAtlas.properOrbit
