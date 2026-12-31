/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/StackComparison.lean,
Git blob 0df51f100518ed5125e19736582c09b3a5027a9a.
Moduli/Nonvanishing/Betti/OrbitDescent.lean,
Git blob 783a2164103677a4f29843197f21d9a05e02df70.
-/
module

public import StackMHS.Betti.Classical.Comparison
public import StackMHS.Betti.Orbit.Interior
public import StackMHS.Boundary.AtlasGermTate

/-!
# Comparing singular cohomology of the open orbit space with stack cohomology

For the complement of a normal crossings divisor in a smooth proper pair,
the complex points of the open atlas have a topological orbit space. Its
ordinary rational singular cohomology maps isomorphically to that of
the open stack by pullback. The comparison uses properness only for
the ambient stack. No pure dimension is needed for the comparison.

Compare K. Behrend, [Cohomology of Stacks, Proposition 36](https://personal.math.ubc.ca/~behrend/CohSta-1.pdf#page=32).
Here descent is proved with rational cochains via invariant germs.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory
open StackMHS.Descent.Groupoid StackMHS.Betti.GermSum
open StackMHS.OrbitComparison OAI.NumberTheory.Transcendence

universe w

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))

/-- Isomorphism classes of complex points of the open groupoid,
with the quotient topology from its object space. -/
abbrev openOrbit : TopCat.{0} := TopCat.of (Orbit A.interior.groupoid b)

/-- The existing germ comparison, transported to the ordinary stack functor. -/
def invariantToStack (i : ℤ) :
    (StackMHS.Betti.GermSum.invariant b A.interiorNerve).H i ≃ₗ[ℚ] SFTStack.H s i (A.interiorStack.{w} hS) := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  have := locallyCompactSpace_pt (objects A.groupoid) b
  exact (restrictionEquiv A.groupoid b (f := A.interiorImmersion) A.interior_cartesian i).trans
    (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv.symm

/-- Pullback along the orbit projection, before the proof of bijectivity. -/
def orbitStackPull (i : ℤ) :
    Betti.cohom ℚ A.openOrbit i →ₗ[ℚ] SFTStack.H s i (A.interiorStack.{w} hS) :=
  (A.invariantToStack hS hp i).toLinearMap.comp (orbitPull A.interior.groupoid b i)

variable [Smooth A.groupoid.objects.hom]

theorem orbitStackPull_bijective (i : ℤ) :
    Function.Bijective (A.orbitStackPull hS hp i) := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  exact (A.invariantToStack hS hp i).bijective.comp
    ((orbitPull_bijective_iff A.interior.groupoid b i).mpr (interior_qiso A i))

/-- Classical rational singular cohomology of the orbit space of the open
atlas computes the ordinary cohomology of the open stack. -/
def orbitCohomology (n : ℕ) :
    HsingQ A.openOrbit n ≃ₗ[ℚ] SFTStack.H s n (A.interiorStack.{w} hS) :=
  (Singular.cohomEquiv A.openOrbit n).trans
    (LinearEquiv.ofBijective _ (A.orbitStackPull_bijective hS hp n))

theorem orbitCohomology_apply (n : ℕ) (x : HsingQ A.openOrbit n) :
    A.orbitCohomology hS hp n x =
      A.orbitStackPull hS hp n (Singular.cohomEquiv A.openOrbit n x) := rfl

end StackMHS.Boundary.NCAtlas
