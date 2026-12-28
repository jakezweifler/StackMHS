module

import StackMHS.Boundary.AtlasGermNaturality
import StackMHS.Boundary.AtlasTestComplement

open CategoryTheory Opposite AlgebraicGeometry Stacks.Groupoids
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS StackMHS.Boundary StackMHS.Betti StackMHS.Betti.GermSum
open StackMHS.Betti.GermSum.Naturality StackMHS.Descent.Groupoid
open scoped Simplicial

#print axioms pull_fromInvariant
#print axioms invPull
#print axioms Naturality.relPull
#print axioms comparison_natural
#print axioms coneEquiv_natural
#print axioms toOrdinary_natural
#print axioms toPair_natural
#print axioms ordinary_augmentation
#print axioms relative_augmentation
#print axioms pull_injective
#print axioms exists_descend
#print axioms pull_descend
#print axioms Cech.vertex_eq
#print axioms Cech.comm_augmentation
#print axioms Cech.isIso_augmentationMap
#print axioms Cech.kernel_square
#print axioms Cech.lifts
#print axioms Cech.ordinaryPull_vertex
#print axioms Cech.ordinaryMHS_apply
#print axioms Cech.ambientPull_vanishes
#print axioms Cech.relativePull_vertex
#print axioms Cech.relativeMHSMap_apply
#print axioms factor_open
#print axioms factor_closed
#print axioms factor_cartesian
#print axioms NCAtlas.GermTest.lift_open
#print axioms NCAtlas.GermTest.lift_closed
#print axioms NCAtlas.GermTest.ordinary_vertex
#print axioms NCAtlas.GermTest.supported_vertex
#print axioms NCAtlas.GermTest.cup
#print axioms NCAtlas.GermTest.ordinaryH_apply
#print axioms NCAtlas.GermTest.relativeH_apply
#print axioms NCAtlas.GermTest.cup_pull
#print axioms NCAtlas.GermTest.onObjects_pull
#print axioms NCAtlas.GermTest.onObjects_apply
#print axioms NCAtlas.exists_germPull

#check @toOrdinary_natural
#check @toPair_natural
#check @Cech.ordinaryMHS_apply
#check @Cech.relativeMHSMap_apply
#check @NCAtlas.exists_germPull

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

example {P Q : SimplicialPair.Pair ℂ} (u : P ⟶ Q) (x : (Relative.invariant b Q).H 1) :
    MHSCat.hom ((SimplicialPair.cohomology s 1).map u.op) (toPair s Q 1 x) =
      toPair s P 1 ((Naturality.relPull b u).H 1 x) :=
  toPair_natural s u 1 x

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]
    {V Y : SchFT ℂ} (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)

example :
    ∃ (r : ∀ n, A.stackRelative n →ₗ[ℚ] relCohom ℚ ((A.testClosed p a).an b) n)
      (o : A.ordinary 1 →ₗ[ℚ] cohom ℚ ((Y.openSub (A.testOpen p a)).pt b) 1),
      ∀ x y, r 2 (A.germCup (show (1 : ℤ) + 1 = 2 by decide) x y) =
        supportCup ((A.testClosed p a).an b) ((A.testInclusion p a).an b)
          (show (1 : ℤ) + 1 = 2 by decide) (o x) (r 1 y) := by
  have relFinite (n : ℤ) : FiniteDimensional ℚ (relCohom ℚ ((A.testClosed p a).an b) n) :=
    StackMHS.Betti.finiteRelCohom b n (A.testClosed p a)
  have ordFinite (n : ℤ) : FiniteDimensional ℚ (cohom ℚ ((Y.openSub (A.testOpen p a)).pt b) n) :=
    StackMHS.Betti.finiteCohom b n (Y.openSub (A.testOpen p a))
  have := A.testReduced p a
  obtain ⟨r,o,_,_,_,hc⟩ := A.exists_germPull p a (A.testClosed p a) (A.testInclusion p a)
    (A.testInclusion p a).truePair_vanishingIdeal (A.testOpen_iff p a)
  exact ⟨fun n => (r n).toLinearMap, (o 1).toLinearMap, hc (by decide : (1 : ℤ) + 1 = 2)⟩
