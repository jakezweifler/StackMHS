module

public import StackMHS.Boundary.AtlasOrbit

/-!
# Top weight on classical singular cohomology of the orbit space

Transport the stack filtrations along the proved orbit comparison. The
resulting surjection starts at the cohomology of mathlib's singular
simplicial set. The comparison, pair and atlas are fixed throughout.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Stack CategoryTheory

universe w

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))

include hp in
theorem finite_orbit (n : ℕ) : FiniteDimensional ℚ (HsingQ A.openOrbit n) :=
  (A.orbitCohomology hS hp n).symm.finiteDimensional

/-- The mixed Hodge structure on the rational singular group, using this atlas. -/
def orbitMHS (n : ℕ) : MHSCat.{0} :=
  letI := A.finite_orbit hS hp n
  MHSCat.of ((SFTStack.H s n (A.interiorStack.{w} hS)).str.transport
    (A.orbitCohomology hS hp n).symm)

/-- Comparison as a mixed Hodge isomorphism, directed from space to stack. -/
def orbitIso (n : ℕ) : A.orbitMHS hS hp n ≅ SFTStack.H s n (A.interiorStack.{w} hS) :=
  letI := A.finite_orbit hS hp n
  (MHS.transportIso (SFTStack.H s n (A.interiorStack.{w} hS)).str
    (A.orbitCohomology hS hp n).symm).symm

theorem orbitIso_apply (n : ℕ) (x : HsingQ A.openOrbit n) :
    MHSCat.hom (A.orbitIso hS hp n).hom x = A.orbitCohomology hS hp n x := by
  let := A.finite_orbit hS hp n
  exact MHS.transportFrom_apply (SFTStack.H s n (A.interiorStack.{w} hS)).str
    (A.orbitCohomology hS hp n).symm x

variable {d n : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (k : ℤ) (hk : -1 ≤ k) (hi : (n : ℤ) + k + 1 = 2 * (d : ℤ))

/-- The boundary quotient on ordinary rational singular cohomology. -/
def orbitBoundary (hi : (n : ℤ) + k + 1 = 2 * (d : ℤ)) :
    HsingQ A.openOrbit n →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  (A.stackBoundary hS hp hd k hk hi).comp (A.orbitCohomology hS hp n).toLinearMap

theorem orbitBoundary_surjective :
    Function.Surjective (A.orbitBoundary hS hp hd k hk hi) :=
  (A.stackBoundary_surjective hS hp hd k hk hi).comp (A.orbitCohomology hS hp n).surjective

theorem orbitBoundary_ker :
    LinearMap.ker (A.orbitBoundary hS hp hd k hk hi) =
      (A.orbitMHS hS hp n).str.W (2 * (d : ℤ) - 1) := by
  let := A.finite_orbit hS hp n
  let e := A.orbitCohomology hS hp n
  change LinearMap.ker ((A.stackBoundary hS hp hd k hk hi).comp e.toLinearMap) =
    ((SFTStack.H s n (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ) - 1)).map e.symm.toLinearMap
  rw [LinearMap.ker_comp, A.stackBoundary_ker hS hp hd k hk hi]
  ext x
  constructor
  · intro hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    exact show e (e.symm y) ∈ _ from (e.apply_symm_apply y).symm ▸ hy

/-- The associated graded isomorphism with the boundary Tate structure. -/
def orbitBoundary_topIso :
    (MHSCat.grWeight (2 * (d : ℤ))).obj (A.orbitMHS hS hp n) ≅
      A.boundaryHomologyMHS d k hk :=
  (MHSCat.grWeight _).mapIso (A.orbitIso hS hp n) ≪≫ A.stackBoundary_topIso hS hp hd k hk hi

end StackMHS.Boundary.NCAtlas
