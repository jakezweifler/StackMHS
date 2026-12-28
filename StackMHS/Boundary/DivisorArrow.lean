module

public import StackMHS.Boundary.NormalizationLift
public import StackMHS.Geometry.NCStrata
public import StackMHS.Betti.Point.Limits

/-!
# The normalization cover as a functorial arrow

An étale map preserving the ideal induces a Cartesian morphism of the
normalization covers. Both composition and identity follow from uniqueness
of the map over the ambient space.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

namespace StackMHS.Boundary.NCAtlas
open Ordered

variable {K : Type} [Field K] (X : SchFT K) (D : X.X.IdealSheafData)
    (hD : IsNormalCrossingsDivisor D)

/-- The finite unramified cover of the boundary used for descent. -/
abbrev cover : Arrow (SchFT K) :=
  have := (NCStrata.normalization D hD).1
  have : IsSFT (divisorNormalization D ≫ (X.closedSub D).π) := {}
  let W : SchFT K := ⟨_, divisorNormalization D ≫ (X.closedSub D).π⟩
  Arrow.mk (⟨divisorNormalization D, rfl⟩ : W ⟶ X.closedSub D)

scoped instance finite_cover : IsFinite (cover X D hD).hom.hom :=
  (NCStrata.normalization D hD).1

scoped instance unramified_cover : Unramified (cover X D hD).hom.hom :=
  (NCStrata.normalization D hD).2.1

scoped instance surjective_cover : Surjective (cover X D hD).hom.hom :=
  (NCStrata.normalization D hD).2.2

variable {X D} {Y : SchFT K} {E : Y.X.IdealSheafData} (hE : IsNormalCrossingsDivisor E)
    (f : X ⟶ Y) [Etale f.hom] (e : D = E.comap f.hom)

/-- The two chart transitions, as a single map of arrows. -/
def coverMap : cover X D hD ⟶ cover Y E hE :=
  Arrow.homMk
    ⟨liftBranch f.hom E e, by
      change liftBranch f.hom E e ≫ divisorNormalization E ≫ E.subschemeι ≫ Y.π =
        divisorNormalization D ≫ D.subschemeι ≫ X.π
      rw [← Category.assoc, (liftNormalization_square _ _ e).w,
        Category.assoc, liftClosed_ι_assoc, f.over]⟩
    ⟨liftClosed f.hom E e, by
      change liftClosed f.hom E e ≫ E.subschemeι ≫ Y.π = D.subschemeι ≫ X.π
      rw [liftClosed_ι_assoc, f.over]⟩
    (SFT.Hom.ext (liftNormalization_square _ _ e).w)

theorem coverMap_cartesian :
    IsPullback (cover X D hD).hom (coverMap hD hE f e).left
      (coverMap hD hE f e).right (cover Y E hE).hom :=
  SFT.isPullback_of_hom (liftNormalization_square f.hom E e).flip

theorem coverMap_closed :
    IsPullback (X.closedImm D) (coverMap hD hE f e).right f (Y.closedImm E) :=
  SFT.isPullback_of_hom (liftClosed_square f.hom E e)

include e in
/-- A morphism of normalization covers over a fixed étale map is unique. -/
theorem coverMap_unique (g : cover X D hD ⟶ cover Y E hE)
    (hg : g.right ≫ Y.closedImm E = X.closedImm D ≫ f) :
    g = coverMap hD hE f e := by
  apply Arrow.hom_ext
  · apply SFT.Hom.ext
    refine normalization_ext f.hom E e ?_ (liftBranch_ambient f.hom E e)
    have he := congrArg SFT.Hom.hom
      (show g.left ≫ (cover Y E hE).hom ≫ Y.closedImm E =
          (cover X D hD).hom ≫ X.closedImm D ≫ f by
        rw [← Category.assoc, g.w, Category.assoc, hg])
    rw [Category.assoc (divisorNormalization D)]
    exact he
  · apply SFT.Hom.ext
    apply (cancel_mono E.subschemeι).mp
    exact (congrArg SFT.Hom.hom hg).trans (liftClosed_ι f.hom E e).symm

end StackMHS.Boundary.NCAtlas
