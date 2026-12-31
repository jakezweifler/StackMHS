module

public import StackMHS.Stacks

/-!
# Mixed Hodge structures on schemes and Deligne–Mumford stacks

These statements specialize the library to ℂ. `HsingQ` uses the singular
simplicial set of a space. For a stack, `DMStack.H` uses cohomological
descent. The last two statements connect the two constructions for the
open part of a smooth proper normal crossings pair.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Boundary
open scoped StackMHS.Betti

universe w

namespace StackMHS.Main

local notation "s" => RingHom.id ℂ

/-- On schemes the stack construction recovers classical cohomology, naturally. -/
def schemes (n : ℕ) :
    Presentation.representable s n ≅ Betti.classicalCohomology s n :=
  Betti.classicalRepresentableIso s n

/-- Smooth projective cohomology is pure of its cohomological degree. -/
theorem smoothProjective (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] (n : ℕ) :
    (Betti.classicalMHS s n X).IsPure n :=
  Betti.classical_pure s n X

variable {B : BigFppfSite.{0}} {h : B.Contains (Sp ℂ)}

/-- The stack input uses only the geometric predicates from AxiomMath/Stacks. -/
theorem stackWeights (X : AlgebraicStacks.{0,w} B (Sp ℂ) h)
    (ht : AlgebraicStacks.IsFiniteType B (Sp ℂ) h (structureMorphism B (Sp ℂ) h X))
    (hd : IsDeligneMumfordStack.{0,w} B (Sp ℂ) h X.val.val)
    (hs : IsSeparatedOver B (Sp ℂ) h X) (n : ℕ) :
    let H := DMStack.H s n (DMStack.ofStack X ht hd hs)
    H.str.W (-1) = ⊥ ∧ H.str.W (2 * (n : ℤ)) = ⊤ :=
  DMStack.weight_bounds s n (DMStack.ofStack X ht hd hs)

/-- Positive cohomology of a smooth separated finite-type DM stack has no weight zero. -/
theorem smoothStack (X : DMStack.{w} B (Sp ℂ) h)
    (hs : AlgebraicStacks.IsSmooth B (Sp ℂ) h
      (structureMorphism B (Sp ℂ) h X.obj.algebraicStack)) (i : ℤ) (hi : 0 < i) :
    (DMStack.H s i X).str.W 0 = ⊥ :=
  DMStack.complex_weightZero_vanishes X hs i hi

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))

/-- The orbit space has the quotient topology on complex points of the open atlas. -/
def openComparison (n : ℕ) :
    HsingQ A.openOrbit n ≃ₗ[ℚ] SFTStack.H s n (A.interiorStack.{w} hS) :=
  A.orbitCohomology hS hp n

/-- Every reduced boundary class lifts to rational singular cohomology.
The kernel is the preceding weight step. -/
theorem topWeight {d n : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (k : ℤ) (hk : -1 ≤ k) (hi : (n : ℤ) + k + 1 = 2 * (d : ℤ)) :
    ∃ π : HsingQ A.openOrbit n →ₗ[ℚ] reducedHomology A.boundary.chains k hk,
      Function.Surjective π ∧ LinearMap.ker π = (A.orbitMHS hS hp n).str.W (2 * (d : ℤ) - 1) :=
  ⟨A.orbitBoundary hS hp hd k hk hi, A.orbitBoundary_surjective hS hp hd k hk hi,
    A.orbitBoundary_ker hS hp hd k hk hi⟩

end StackMHS.Main
