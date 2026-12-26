module

public import StackMHS.Descent.GroupoidDescent
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionGroupoid

/-!
# Invariance under smooth restriction of groupoid schemes

For the actual restriction groupoid of Stacks, Tag 02VB, the full
faithfulness theorem on generalized points is already in the pinned
Stacks development. The separated finite-type property follows successively
for the individual pullbacks defining the restricted arrow scheme.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G : GroupoidScheme S} {U : Over S} {g : U ⟶ G.objects}
    (X : Restriction G g)

scoped instance restrictionObjectsSFT [IsSFT U.hom] :
    IsSFT X.groupoid.objects.hom := by
  rw [X.objects_eq]
  infer_instance

scoped instance restrictionArrowsSFT [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT U.hom] :
    IsSFT X.groupoid.arrows.hom := by
  rw [X.arrows_eq]
  have := isSFT_pullback (IsPullback.of_hasPullback g G.target)
  have := isSFT_pullback (IsPullback.of_hasPullback G.source g)
  exact isSFT_pullback (IsPullback.of_hasPullback (pullback.snd g G.target)
    (pullback.fst G.source g))

/-- Restriction induces a fully faithful functor on all test schemes. -/
def restrictionFullyFaithful (T : Over S) : (X.hom.evaluation T).FullyFaithful :=
  (X.evaluation_fullyFaithful T).some

theorem restriction_smooth [Smooth g.left] : Smooth X.hom.mapObjects.left := by
  have : IsIso (eqToHom X.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom X.objects_eq)))
  rw [X.mapObjects_eq, Over.comp_left]
  infer_instance

theorem restriction_surjective [Surjective g.left] : Surjective X.hom.mapObjects.left := by
  have : IsIso (eqToHom X.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom X.objects_eq)))
  rw [X.mapObjects_eq, Over.comp_left]
  infer_instance

/-- Smooth surjective restriction on objects preserves cohomology of
the groupoid nerve, without any extra assumptions on the arrow lifts. -/
theorem bijective_restriction (G : GroupoidScheme S) {U : Over S} (g : U ⟶ G.objects)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT U.hom]
    (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) [Smooth g.left] [Surjective g.left] :
    Function.Bijective (SimplicialBetti.pullB s R a (nerveMap (restrict G g).hom)) := by
  have := restriction_smooth (restrict G g)
  have := restriction_surjective (restrict G g)
  exact bijective_nerveMap _ s R a (restrictionFullyFaithful (restrict G g))

end StackMHS.Descent.Groupoid
