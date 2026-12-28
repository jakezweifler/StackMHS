import StackMHS.Geometry.OrbitGood

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Set
open StackMHS.Descent.Groupoid
open OAI.NumberTheory.Transcendence.Analytic

#check @finite_analytic_preimage
#check @exists_good_open
#check @exists_good_orbits

#print axioms finite_analytic_preimage
#print axioms isOpen_image_of_etale
#print axioms lift_of_mem_open_image
#print axioms holIsoAt_of_mem_open
#print axioms finite_analytic_orbit
#print axioms finite_orbit_lifts
#print axioms exists_good_open
#print axioms mem_open_of_eq_orbit
#print axioms exists_good_orbits

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [Smooth (objects G).π]

/-- An étale surjection works on the full source. -/
example {V Y : SchFT ℂ} (p : V ⟶ Y) (q : V ⟶ objects G)
    [Etale q.hom] [Surjective q.hom] :
    ∃ T : Set ((objects G).pt b), Dense T ∧
      (∀ x ∈ T, {y | ∃ v, p.an b v = y ∧ orbit G b (q.an b v) = orbit G b x}.Finite) ∧
      (∀ x ∈ T, {y | ∃ v, p.an b v = y ∧ orbit G b (q.an b v) = orbit G b x}.Nonempty) ∧
      (∀ x ∈ T, ∀ v, orbit G b (q.an b v) = orbit G b x → HolIsoAt (q.an b) v) := by
  apply exists_good_orbits G p q ⊤
  · exact dense_univ
  · change Dense (q.hom '' univ)
    rw [image_univ,range_eq_univ.mpr q.hom.surjective]
    exact dense_univ
