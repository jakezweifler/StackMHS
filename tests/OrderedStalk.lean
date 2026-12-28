module

import StackMHS.Boundary.OrderedStalk

open AlgebraicGeometry CategoryTheory Stacks.Divisors
open StackMHS.Boundary.OrderedStalk StackMHS.Boundary.Ordered

#check labels
#check finite_labels
#check nonempty_labels_iff
#check embeddingEquiv
#check embeddingEquiv_pull
#check prepend_d
#check tuples_exact
#check ordinaryIso
#check exact_of_label
#check normalizationFibre
#check finite_normalization_labels
#check normalization_labels_iff
#check normalization_injections
#check exact_of_mem
#check exact_succ
#check empty_of_notMem
#check augmentation_of_notMem

#print axioms labelClosedPoints
#print axioms finite_labels
#print axioms nonempty_labels_iff
#print axioms embeddingEquiv
#print axioms embeddingEquiv_pull
#print axioms prepend_d
#print axioms tuples_exact
#print axioms emptyAugmentation
#print axioms chainsIso
#print axioms ordinaryIso
#print axioms exact_of_label
#print axioms finite_normalization_labels
#print axioms normalization_labels_iff
#print axioms normalization_injections
#print axioms exact_of_mem
#print axioms exact_succ
#print axioms empty_of_notMem
#print axioms augmentation_of_notMem

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (D : X.IdealSheafData)
    (hD : IsNormalCrossingsDivisor D) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Sp Ω ⟶ X)

include hD

/-- A geometric point over the divisor also gives exactness at the augmentation. -/
example (hx : x (IsLocalRing.closedPoint Ω) ∈ D.support) :
    CategoryTheory.Limits.IsZero ((normalizationFibre D x).cochains.homology 0) :=
  (exact_of_mem D hD x hx 0).isZero_homology

omit hD [IsAlgClosed Ω] in
/-- At a point with one label there are no edges. -/
example (h : Subsingleton (labels (normalizationToAmbient D) x)) :
    IsEmpty ((normalizationFibre D x).Cell 2) := by
  constructor
  intro a
  have e := toEmbedding (normalizationToAmbient D) x a
  exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subsingleton.elim _ _))

example (hx : x (IsLocalRing.closedPoint Ω) ∉ D.support) :
    Nonempty ((normalizationFibre D x).cochains.homology 0 ≃ₗ[ℚ] ℚ) :=
  ⟨augmentation_of_notMem D hD x hx⟩
