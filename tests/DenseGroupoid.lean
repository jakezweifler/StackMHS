import StackMHS.Geometry.DenseGroupoid

open AlgebraicGeometry Stacks.Groupoids StackMHS.Descent.Groupoid

#check exists_dense_invariant_le
#check exists_dense_invariant_finite

#print axioms StackMHS.Descent.Groupoid.exists_dense_invariant_le
#print axioms StackMHS.Descent.Groupoid.exists_dense_invariant_finite

-- The restricted source has both properties used by normalized transfer.
example {K : Type} [Field K] (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [Etale (source G).hom] :
    ∃ V : (objects G).X.Opens, Dense (V : Set (objects G).X) ∧
      (source G).hom ⁻¹ᵁ V = (target G).hom ⁻¹ᵁ V ∧
      IsProper ((source G).hom ∣_ V) ∧ Etale ((source G).hom ∣_ V) := by
  obtain ⟨V, hd, hi, hf⟩ := exists_dense_invariant_finite G
  exact ⟨V, hd, hi, inferInstance, inferInstance⟩
