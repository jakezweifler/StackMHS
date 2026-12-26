module

import StackMHS.Hodge.Scheme

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

-- Inspect both the arguments and the proof dependencies of the public results.
#check @schemeMHS
#print axioms schemeMHS
#check @schemePull
#print axioms schemePull
#check @schemeCohomology
#print axioms schemeCohomology
#check @schemePull_strictW
#print axioms schemePull_strictW
#check @schemePull_strictF
#print axioms schemePull_strictF
#check @scheme_weights
#print axioms scheme_weights
#check @scheme_smooth_lower
#print axioms scheme_smooth_lower
#check @scheme_pure
#print axioms scheme_pure
#check @scheme_degree_zero
#print axioms scheme_degree_zero
#check @schemePair
#print axioms schemePair
#check @schemePair_weights
#print axioms schemePair_weights
#check @schemeCompactSupport
#print axioms schemeCompactSupport
#check @simplicialSchemeMHS
#print axioms simplicialSchemeMHS
#check @simplicialCohomology
#print axioms simplicialCohomology
#check @simplicialScheme_weights
#print axioms simplicialScheme_weights
#check @smoothDescent
#print axioms smoothDescent
#check @etaleDescent
#print axioms etaleDescent

-- An actual complex scheme, with the identity embedding, in any degree.
example (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] (i : ℤ) :
    (schemeMHS (RingHom.id ℂ) i X).IsPure i :=
  scheme_pure _ _ _

-- Smooth descent in degree one is an isomorphism in the filtered category.
example (p : Arrow (SchFT ℂ)) [Surjective p.hom.hom] [Smooth p.hom.hom] :
    Nonempty (MHSCat.of (schemeMHS (RingHom.id ℂ) 1 p.right) ≅
      MHSCat.of (simplicialSchemeMHS (RingHom.id ℂ) 1 p.cechNerve)) :=
  ⟨smoothDescent _ _ p⟩

-- Every pullback of a degree-one class in W₁ admits a lift in W₁.
example {X Y : SchFT ℂ} (f : X ⟶ Y) (x : OAI.NumberTheory.Transcendence.Betti.cohom ℚ
    (X.pt (Sp.pt (RingHom.id ℂ))) 1)
    (hx : x ∈ LinearMap.range (schemePull (RingHom.id ℂ) 1 f).toLinearMap)
    (hw : x ∈ (schemeMHS (RingHom.id ℂ) 1 X).W 1) :
    ∃ y ∈ (schemeMHS (RingHom.id ℂ) 1 Y).W 1, schemePull (RingHom.id ℂ) 1 f y = x := by
  change x ∈ ((schemeMHS (RingHom.id ℂ) 1 Y).W 1).map
    (OAI.NumberTheory.Transcendence.Betti.pullH ℚ (f.an (Sp.pt (RingHom.id ℂ))) 1)
  rw [schemePull_strictW]
  exact ⟨hx, hw⟩
