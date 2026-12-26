module

import StackMHS.Hodge.Scheme
import StackMHS.Hodge.LocalizationNatural
import StackMHS.Hodge.SupportBaseChange

open AlgebraicGeometry CategoryTheory
open StackMHS StackMHS.Betti StackMHS.Compactification

#check @ProperPair.supportIso_natural
#check @openPush_model
#check @openPush_properPull
#check @localizationDelta_natural
#check @localization
#check @MHSCat.LongExact.weight
#check @MHSCat.LongExact.grWeight
#check @MHSCat.LongExact.hodge
#print axioms ProperPair.supportIso_natural
#print axioms ProperPair.supportIso_compare
#print axioms ProperPair.induced_refine
#print axioms ProperPair.induced_unique
#print axioms openPush_model
#print axioms openPush_id
#print axioms openPush_comp
#print axioms Localization.complement
#print axioms Localization.excisionIso
#print axioms Localization.openPush_openIso
#print axioms Localization.properPull_closedIso
#print axioms Localization.longExact
#print axioms localization
#print axioms openPush_properPull_of_subset
#print axioms openPush_properPull
#print axioms Localization.excision_natural
#print axioms Localization.triple_natural
#print axioms Localization.connecting_natural
#print axioms Localization.connecting_eq
#print axioms localizationDelta_model
#print axioms localizationDelta_natural

section

variable {K : Type} [Field K] (s : K →+* ℂ) {Z U X : SchFT K}
    (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)

/-- A compactification of X suffices, even for singular complements. -/
example [IsQuasiProjective X.π] :
    ∃ (_ : Nonempty (Compactification X)) (_ : Nonempty (Compactification Z))
      (_ : Nonempty (Compactification U)),
      MHSCat.LongExact (fun i => openPush s i u)
        (fun i => properPull s i z) (localizationDelta s u z h) := by
  obtain ⟨A⟩ := exists_of_quasiProjective X
  have hx : Nonempty (Compactification X) := ⟨A⟩
  have hz : Nonempty (Compactification Z) := ⟨Localization.closedModel A z⟩
  have hu : Nonempty (Compactification U) := ⟨(Localization.openModel A z u h).dense⟩
  exact ⟨hx, hz, hu, localization s u z h⟩

variable [Nonempty (Compactification X)] [Nonempty (Compactification Z)]
    [Nonempty (Compactification U)]

include h in
example (i n : ℤ) :
    Function.Exact ((MHSCat.hom (openPush s i u)).weightMap n)
      ((MHSCat.hom (properPull s i z)).weightMap n) :=
  ((localization s u z h).weight n).mid i

example (i : ℤ) :
    Function.Exact ((MHSCat.hom (properPull s i z)).grWeightMap 0)
      ((MHSCat.hom (localizationDelta s u z h (show i + 1 = i + 1 from rfl))).grWeightMap 0) :=
  ((localization s u z h).grWeight 0).right rfl

example (i p : ℤ) :
    Function.Exact ((MHSCat.hom (localizationDelta s u z h (show i + 1 = i + 1 from rfl))).hodgeMap p)
      ((MHSCat.hom (openPush s (i+1) u)).hodgeMap p) :=
  ((localization s u z h).hodge p).left rfl

end
