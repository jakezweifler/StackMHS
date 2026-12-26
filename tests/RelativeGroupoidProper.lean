module

import StackMHS.Boundary.RelativeGroupoidProper

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Betti StackMHS.FiniteAction StackMHS.GroupoidBetti

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    (i : ℤ) {U X : SchFT K} [Nonempty (Compactification U)] [Nonempty (Compactification X)]
    (a : G →* End U) (c : G →* End X) (u : U ⟶ X) [IsOpenImmersion u.hom]
    (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)

/-- If the open carries no lost supports in this degree, extension by
zero lands injectively even in ordinary quotient cohomology. -/
theorem open_forget_mono [Mono (forgetCompact s i a)] :
    Mono (supportOpen s i a c u eu ≫ forgetCompact s i c) := by
  have h : Mono ((supportOpen s i a c u eu ≫ forgetCompact s i c) ≫
      pull s i (FiniteAction.hom a c (MonoidHom.id G) u eu)) := by
    rw [Category.assoc, supportOpen_restrict]
    infer_instance
  exact mono_of_mono _ (pull s i (FiniteAction.hom a c (MonoidHom.id G) u eu))

/-- For a proper open, the hypothesis of the preceding test follows
without a choice of a map between compactifications. -/
theorem proper_open_forget_mono [IsProper U.π] :
    Mono (supportOpen s i a c u eu ≫ forgetCompact s i c) := by
  have := forgetCompact_proper s i a
  exact open_forget_mono s i a c u eu

#print axioms ProperPair.openPush_forget
#print axioms ProperPair.localizationDelta_supportIso
#print axioms ProperPair.supportIso_forget
#print axioms Betti.openPush_restrict
#print axioms Compactification.openPush_forget
#print axioms Compactification.localizationDelta_compactSupportIso
#print axioms FiniteAction.supportPull_restriction
#print axioms FiniteAction.supportOpen_restriction
#print axioms FiniteAction.supportDelta_restriction
#print axioms FiniteAction.supportOpen_restrict
#print axioms FiniteAction.supportOpen_forget
#print axioms FiniteAction.supportPull_forget
#print axioms FiniteAction.supportDelta_forget
#print axioms proper_open_forget_mono
