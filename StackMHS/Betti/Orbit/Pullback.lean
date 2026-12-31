/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/OrbitPullback.lean,
Git blob 2a8f9eaff5e1a34a399a3fecfa17747a919c7852.
-/
module

public import StackMHS.Duality.GermNerve
public import StackMHS.Duality.GermOpen
public import StackMHS.Betti.Singular.ZoneCompare

/-!
# Pullback from the ordinary orbit space

An orbit is constant on each arrow. Thus pulling back along the orbit
projection lands in the equalizer of the two face maps on germ cochains.
The quasi-isomorphism from ordinary singular cochains to their germs uses
the existing Betti comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids StackMHS.Descent.Groupoid
open StackMHS.Betti.GermSum OAI.NumberTheory.Transcendence

namespace StackMHS.OrbitComparison

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom]
    [IsSFT G.arrows.hom] (b : S.pt ℂ)

/-- The class of the object of a zero-simplex. -/
def project : C(level b (nerve G) 0, Orbit G b) :=
  ⟨orbit G b ∘ objHomeo G b, (isQuotientMap_orbit G b).continuous.comp
    (objHomeo G b).continuous⟩

theorem project_faces :
    (project G b).comp (drop b (nerve G) 0) = (project G b).comp (tip b (nerve G)) := by
  apply ContinuousMap.ext
  intro a
  change orbit G b (objHomeo G b (drop b (nerve G) 0 a)) =
    orbit G b (objHomeo G b (tip b (nerve G) a))
  rw [objHomeo_drop, objHomeo_tip]
  exact orbit_source G b _

/-- The actual pullback of rational germ cochains. -/
def invariantPull : cochains (Orbit G b) ⟶ₖ invariant b (nerve G) :=
  (rows b (nerve G)).lift (pull (project G b)) (by
    intro i x
    apply (mem_rows b _ _).mpr
    apply (Sections.mem_fixed _ _ _).mpr
    exact (pull_comp_apply (project G b) (drop b (nerve G) 0) x).symm.trans
      ((congrArg (fun f => (pull f).f i x) (project_faces G b)).trans
        (pull_comp_apply (project G b) (tip b (nerve G)) x)))

/-- The map on degree-i cohomology, after passing from ordinary singular
cochains on the orbit space to their germs. -/
def orbitPull (i : ℤ) :
    Betti.cohom ℚ (Orbit G b) i →ₗ[ℚ] (invariant b (nerve G)).H i :=
  ((invariantPull G b).H i).toRatLinearMap.comp Betti.Zone.allEquiv.toLinearMap

theorem orbitPull_bijective_iff (i : ℤ) :
    Function.Bijective (orbitPull G b i) ↔ Function.Bijective ((invariantPull G b).H i) :=
  Function.Bijective.of_comp_iff _ (Betti.Zone.allEquiv (X := Orbit G b) (A := ℚ) (i := i)).bijective

end StackMHS.OrbitComparison
