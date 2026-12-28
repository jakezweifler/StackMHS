module

public import StackMHS.Boundary.AtlasEtaleDuality

/-!
# Top weight via a proper étale presentation

For a normal crossings atlas with smooth proper chart and proper source,
the dual of the geometric boundary injection is surjective. It identifies
the top weight quotient with reduced homology of the boundary.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory StackMHS.Descent.Groupoid
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i : ℤ} (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

abbrev boundaryTrace (hi : i + k + 1 = 2 * (d : ℤ)) :
    MHS.Hom ((A.ordinary i).str.tensor (A.stackRelative (k+1)).str) (MHS.tate (-(d : ℤ))) :=
  A.etaleTrace (RingHom.id ℂ) hd (show i + (k+1) = 2 * (d : ℤ) from (add_assoc i k 1).symm.trans hi)

theorem boundaryTrace_perfect :
    (TensorProduct.curry (A.boundaryTrace hd k hi).toLinearMap).IsPerfPair :=
  A.etaleTrace_perfect (RingHom.id ℂ) hd _

def etaleBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    A.ordinary i →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  A.dualInjection k hk (A.boundaryTrace hd k hi)

omit [IsProper (source A.groupoid).hom] in
theorem etaleBoundary_eval (x : A.ordinary i) (z : reducedCohomology A.boundary.chains k hk) :
    homologyToDual A.boundary.chains (augmentedDegree k hk) (A.etaleBoundary hd k hk hi x) z =
      A.boundaryTrace hd k hi (x ⊗ₜ[ℚ] A.stackInjection k hk z) :=
  A.dualInjection_eval k hk (A.boundaryTrace hd k hi) x z

theorem etaleBoundary_surjective :
    Function.Surjective (A.etaleBoundary hd k hk hi) :=
  A.dualInjection_surjective k hk _ (A.boundaryTrace_perfect hd k hi)

theorem etaleBoundary_ker :
    LinearMap.ker (A.etaleBoundary hd k hk hi) =
      (A.ordinary i).str.W (2 * (d : ℤ) - 1) :=
  A.dualInjection_ker k hk _ (A.boundaryTrace_perfect hd k hi)

include hd hi in
theorem etaleBoundary_weight_top :
    (A.ordinary i).str.W (2 * (d : ℤ)) = ⊤ :=
  A.dualInjection_weight_top k _ (A.boundaryTrace_perfect hd k hi)

def etaleBoundary_top (hi : i + k + 1 = 2 * (d : ℤ)) :
    Filtered.Graded (A.ordinary i).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology A.boundary.chains k hk :=
  A.dualInjection_top k hk _ (A.boundaryTrace_perfect hd k hi)

theorem etaleBoundary_factorization :
    (A.etaleBoundary_top hd k hk hi).toLinearMap.comp
      ((A.ordinary i).str.projectTopWeight (2 * (d : ℤ))
        (A.etaleBoundary_weight_top hd k hi)).toLinearMap =
      A.etaleBoundary hd k hk hi :=
  A.dualInjection_factorization k hk _ (A.boundaryTrace_perfect hd k hi)

end StackMHS.Boundary.NCAtlas
