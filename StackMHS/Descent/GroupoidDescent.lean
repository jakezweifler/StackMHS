module

public import StackMHS.Descent.GroupoidLift
public import StackMHS.Descent.RelativeScheme

/-!
# Smooth refinement invariance for nerves of groupoid schemes

An internal functor fully faithful on all test schemes and smooth surjective
on objects induces an isomorphism on cohomology of the groupoid nerves.
This uses the actual map of Stacks simplicial schemes, without a representable
space serving as quotient and without a global section. Essential surjectivity
alone is not used as a substitute for smooth surjectivity on objects.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- In degree zero the map of nerves is the map of objects up to
the canonical identifications. -/
theorem nerveMap_zero :
    ((nerveMap f).app (op ⦋0⦌)).hom =
      (objectsIso G).hom.hom ≫ f.mapObjects.left ≫ (objectsIso H).inv.hom := by
  have h := congrArg (fun g => g.hom) (nerveMap_objects f)
  simp only [SFT.comp_hom, mapOver_hom] at h
  rw [← Category.assoc, ← h, Category.assoc, SFT.hom_inv_hom, Category.comp_id]

theorem nerveMap_smooth (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] (n : ℕ) :
    Smooth ((nerveMap f).app (op ⦋n⦌)).hom := by
  have : Smooth ((nerveMap f).app (op ⦋0⦌)).hom := by rw [nerveMap_zero]; infer_instance
  exact (lifts_nerveMap f hf).smooth n

theorem nerveMap_surjective (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Surjective f.mapObjects.left] (n : ℕ) :
    Surjective ((nerveMap f).app (op ⦋n⦌)).hom := by
  have : Surjective ((nerveMap f).app (op ⦋0⦌)).hom := by rw [nerveMap_zero]; infer_instance
  exact (lifts_nerveMap f hf).surjective n

theorem nerveMap_etale (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Etale f.mapObjects.left] (n : ℕ) :
    Etale ((nerveMap f).app (op ⦋n⦌)).hom := by
  have : Etale ((nerveMap f).app (op ⦋0⦌)).hom := by rw [nerveMap_zero]; infer_instance
  exact (lifts_nerveMap f hf).etale n

/-- A fully faithful morphism of groupoid schemes, smooth surjective on
objects, induces an isomorphism on singular cohomology, in every degree
and over any coefficient ring. -/
theorem bijective_nerveMap (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth f.mapObjects.left] [Surjective f.mapObjects.left] :
    Function.Bijective (SimplicialBetti.pullB s R a (nerveMap f)) := by
  have := nerveMap_smooth f hf 0
  have := nerveMap_surjective f hf 0
  exact (lifts_nerveMap f hf).bijective_of_smooth s R a

end StackMHS.Descent.Groupoid
