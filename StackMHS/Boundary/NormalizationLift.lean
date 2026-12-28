module

public import StackMHS.Boundary.NormalCrossings
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty

/-!
# Lifting étale chart transitions to the normalizations

Uniqueness over the ambient follows by cancelling the closed immersion
and using the universal property of normalization. Étaleness ensures
that generic points map to generic points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

universe u

namespace StackMHS.Boundary.NCAtlas

open Ordered

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Etale f] {D : X.IdealSheafData} (E : Y.IdealSheafData)
    (e : D = E.comap f)

/-- Restrict the given transition to the divisor. -/
def liftClosed : D.subscheme ⟶ E.subscheme := by
  subst D
  exact comapSubschemeMap f E

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Etale f] in
theorem liftClosed_square : IsPullback D.subschemeι (liftClosed f E e) f E.subschemeι := by
  subst D
  exact isPullback_comapSubschemeMap f E

theorem liftNormalization_square :
    IsPullback (liftBranch f E e) (divisorNormalization D)
      (divisorNormalization E) (liftClosed f E e) := by
  subst D
  exact isPullback_comapNormalizationMap f E

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Etale f] in
@[reassoc] theorem liftClosed_ι :
    liftClosed f E e ≫ E.subschemeι = D.subschemeι ≫ f :=
  (liftClosed_square f E e).w.symm

@[reassoc] theorem liftBranch_ambient :
    liftBranch f E e ≫ normalizationToAmbient E = normalizationToAmbient D ≫ f :=
  (liftBranch_square f E e).w.symm

include e in
theorem normalization_ext {g h : divisorNormalizationScheme D ⟶ divisorNormalizationScheme E}
    (hg : g ≫ normalizationToAmbient E = normalizationToAmbient D ≫ f)
    (hh : h ≫ normalizationToAmbient E = normalizationToAmbient D ≫ f) : g = h := by
  subst D
  have : IsLocallyNoetherian E.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian E.subschemeι
  have : IsLocallyNoetherian (E.comap f).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (E.comap f).subschemeι
  have : IsNormal (divisorNormalizationScheme (E.comap f)) :=
    (E.comap f).subscheme.isNormal_normalizationScheme _
  have hu : ∃! a : divisorNormalizationScheme (E.comap f) ⟶ divisorNormalizationScheme E,
      a ≫ divisorNormalization E =
        divisorNormalization (E.comap f) ≫ comapSubschemeMap f E := by
    refine Scheme.existsUnique_lift_normalization _ _ fun η => ?_
    exact (comapSubschemeMap f E).mem_genericPoints_of_flat
      ((E.comap f).subscheme.normalization_mem_genericPoints _ η.property)
  apply hu.unique
  · rw [← cancel_mono E.subschemeι, Category.assoc, Category.assoc,
      ← comapSubschemeMap_comp, ← Category.assoc (divisorNormalization _)]
    exact hg
  · rw [← cancel_mono E.subschemeι, Category.assoc, Category.assoc,
      ← comapSubschemeMap_comp, ← Category.assoc (divisorNormalization _)]
    exact hh

end StackMHS.Boundary.NCAtlas
