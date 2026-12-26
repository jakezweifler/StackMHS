module

public import StackMHS.Hodge.Groupoid
public import StackMHS.Descent.GroupoidDescent

/-!
# Invariance of the geometric mixed Hodge structure under smooth refinement

The stable pullback for a fully faithful functor smooth surjective on
objects is a geometric MHS morphism. The relative coskeleton comparison
proves that its underlying map is bijective. Strictness supplies an inverse
in MHS. The comparison respects composition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {G H L : GroupoidScheme (Sp K)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom] [IsSFT L.objects.hom] [IsSFT L.arrows.hom]

theorem isIso_pull (f : GroupoidScheme.Hom G H) (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] [Surjective f.mapObjects.left] : IsIso (pull s i f) :=
  MHSCat.isIso_of_bijective _ (bijective_nerveMap f (Sp.pt s) ℚ i hf)

/-- Canonical comparison for a fully faithful smooth cover on objects. -/
def refinementIso (f : GroupoidScheme.Hom G H) (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] [Surjective f.mapObjects.left] :
    cohomology s i H ≅ cohomology s i G :=
  @asIso _ _ _ _ (pull s i f) (isIso_pull s i f hf)

@[simp] theorem refinementIso_hom (f : GroupoidScheme.Hom G H)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] [Surjective f.mapObjects.left] :
    (refinementIso s i f hf).hom = pull s i f := rfl

theorem refinementIso_comp (f : GroupoidScheme.Hom G H) (g : GroupoidScheme.Hom H L)
    (u : GroupoidScheme.Hom G L) (ho : u.mapObjects = f.mapObjects ≫ g.mapObjects)
    (ha : u.mapArrows = f.mapArrows ≫ g.mapArrows)
    (hf : ∀ T, (f.evaluation T).FullyFaithful) (hg : ∀ T, (g.evaluation T).FullyFaithful)
    (hu : ∀ T, (u.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] [Surjective f.mapObjects.left]
    [Smooth g.mapObjects.left] [Surjective g.mapObjects.left]
    [Smooth u.mapObjects.left] [Surjective u.mapObjects.left] :
    refinementIso s i u hu = refinementIso s i g hg ≪≫ refinementIso s i f hf :=
  Iso.ext (pull_comp s i f g u ho ha)

end StackMHS.GroupoidBetti
