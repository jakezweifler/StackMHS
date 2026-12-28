import StackMHS.Geometry.OrbitTest

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid

#check OrbitTest.dense_interior
#check OrbitTest.exists_listing
#check OrbitTest.exists_model
#check OrbitTest.Model.covers
#check OrbitTest.Model.extend_transition
#check OrbitTest.Model.etale_good
#check OrbitTest.Model.rel_comp
#check OrbitTest.Model.hom
#check exists_orbitTest

#print axioms OrbitTest.isClosed_full
#print axioms OrbitTest.exists_full
#print axioms OrbitTest.list_of_full
#print axioms OrbitTest.dense_interior
#print axioms OrbitTest.exists_listing
#print axioms OrbitTest.exists_model
#print axioms OrbitTest.Model.rdim
#print axioms OrbitTest.Model.covers
#print axioms OrbitTest.Model.extend_transition
#print axioms OrbitTest.Model.cover_etale
#print axioms OrbitTest.Model.etale_good
#print axioms OrbitTest.Model.dense_image
#print axioms OrbitTest.Model.rel_comp
#print axioms OrbitTest.Model.hom
#print axioms exists_orbitTest

/-- On an affine chart of pure dimension two the test is a proper
surface, with an actual dominant map of object schemes on its cover. -/
example (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom]
    [CompactSpace (Orbit G (Sp.pt (RingHom.id ℂ)))]
    [IsAffine (objects G).X] [IsAffine (arrows G).X]
    [Smooth (objects G).π] (hd : ∀ x, (objects G).π.rdim x = 2) :
    ∃ (Y V : SchFT ℂ) (p : V ⟶ Y)
      (H : GroupoidScheme.Hom (cechGroupoid (OrbitTest.overMap p)) G),
      IsProper Y.π ∧ Smooth Y.π ∧ (∀ y, Y.π.rdim y = 2) ∧ Etale p.hom ∧
      Surjective p.hom ∧ IsDominant H.mapObjects.left := by
  have := IsQuasiProjective.of_affine (objects G).π
  have := IsQuasiProjective.of_affine (arrows G).π
  obtain ⟨Y, V, p, T, H, hY, hs, hdim, he, hsur, _, _, h⟩ := exists_orbitTest G hd
  exact ⟨Y, V, p, H, IsProjective.isProper Y.π, hs, hdim, he, hsur,
    ⟨h.mono (Set.image_subset_range _ _)⟩⟩
