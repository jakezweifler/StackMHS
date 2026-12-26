module

public import StackMHS.Hodge.GroupoidRefinement
public import StackMHS.Descent.GroupoidRestriction

/-!
# Changing the atlas by smooth restriction

For the actual restriction groupoid of Stacks, compare the cohomology of
two smooth changes of atlas via their common base presentation. The
comparisons satisfy the cocycle in rational mixed Hodge structures.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme
open StackMHS.Descent.Groupoid

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    {U V W : Over (Sp K)} [IsSFT U.hom] [IsSFT V.hom] [IsSFT W.hom]
    (p : U ⟶ G.objects) (q : V ⟶ G.objects) (r : W ⟶ G.objects)
    [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]
    [Smooth r.left] [Surjective r.left]

/-- Any presentation of the restriction yields the same comparison
through G, independently of the pullback models used to construct it. -/
def restrictionModelIso (D : Restriction G p) :
    cohomology s i G ≅ cohomology s i D.groupoid := by
  have := restriction_smooth D
  have := restriction_surjective D
  exact refinementIso s i D.hom (restrictionFullyFaithful D)

@[simp] theorem restrictionModelIso_hom (D : Restriction G p) :
    (restrictionModelIso s i G p D).hom = pull s i D.hom := rfl

/-- Smooth surjective change of the object scheme of an SFT groupoid. -/
def restrictionIso : cohomology s i G ≅ cohomology s i ((AlgebraicGeometry.GroupoidScheme.restrict G p).groupoid) :=
  restrictionModelIso s i G p (AlgebraicGeometry.GroupoidScheme.restrict G p)

@[simp] theorem restrictionIso_hom :
    (restrictionIso s i G p).hom = pull s i ((AlgebraicGeometry.GroupoidScheme.restrict G p).hom) := rfl

/-- Comparison of two smooth changes of atlas. -/
def compareRestrictions :
    cohomology s i ((AlgebraicGeometry.GroupoidScheme.restrict G p).groupoid) ≅ cohomology s i ((AlgebraicGeometry.GroupoidScheme.restrict G q).groupoid) :=
  (restrictionIso s i G p).symm ≪≫ restrictionIso s i G q

@[simp] theorem compareRestrictions_self :
    compareRestrictions s i G p p = Iso.refl _ := by
  simp [compareRestrictions]

@[simp] theorem compareRestrictions_symm :
    (compareRestrictions s i G p q).symm = compareRestrictions s i G q p := rfl

theorem compareRestrictions_trans :
    compareRestrictions s i G p q ≪≫ compareRestrictions s i G q r =
      compareRestrictions s i G p r := by
  simp [compareRestrictions]

end StackMHS.GroupoidBetti
