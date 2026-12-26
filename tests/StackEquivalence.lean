import StackMHS.Descent.StackEquivalence
import StackMHS.Descent.StackPresentation

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent
open StackMHS.Descent.Groupoid

#check @StackPresentation.smooth
#check @StackEquivalence.IsEquivalence
#check @StackEquivalence.fullyFaithful
#check @StackEquivalence.smooth_surjective
#check @StackEquivalence.bijective

#print axioms StackPresentation.source_smooth
#print axioms StackPresentation.target_smooth
#print axioms StackPresentation.realizationIso
#print axioms StackPresentation.smooth
#print axioms StackPresentation.nerve
#print axioms presheaf_arrow_lift
#print axioms arrow_lift_equiv
#print axioms uniqueLiftAt_of_two
#print axioms fullyFaithful_of_uniqueLiftAt
#print axioms StackEquivalence.uniqueLiftAt_site
#print axioms StackEquivalence.uniqueLiftAt
#print axioms StackEquivalence.fullyFaithful
#print axioms triangle_iff
#print axioms translate_iff
#print axioms isPullback_reach
#print axioms smooth_self_reach
#print axioms StackEquivalence.smooth_of_factor
#print axioms StackEquivalence.smooth_surjective_of_sieve
#print axioms StackEquivalence.lift_of_saturation
#print axioms StackEquivalence.smooth_surjective
#print axioms StackEquivalence.bijective

/-- A fully faithful fppf refinement with smooth source in the
refining groupoid gives an integral comparison in all degrees. The
covering map on objects itself need not be assumed smooth. -/
example {S : Scheme.{0}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
    (B : BigFppfSite.{0}) (hS : B.Contains S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (h : ∀ T, (f.evaluation T).FullyFaithful)
    [Flat f.mapObjects.left] [LocallyOfFinitePresentation f.mapObjects.left]
    [Surjective f.mapObjects.left] (s : S.pt ℂ) (i : ℤ) :
    Function.Bijective (SimplicialBetti.pullB s ℤ i (StackMHS.Descent.Groupoid.nerveMap f)) :=
  StackEquivalence.bijective f B hS hU hR hV hA
    (Stacks.Groupoids.GroupoidScheme.nonempty_isEquivalenceOver_quotientStackMap_realizationHom
      f B hS hU hR (B.contains_pullback_left G.source G.target hR hR)
      hV hA (B.contains_pullback_left H.source H.target hA hA) (fun T => ⟨h T⟩) inferInstance inferInstance inferInstance) s ℤ i
