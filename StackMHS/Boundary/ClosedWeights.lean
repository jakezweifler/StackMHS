module

public import StackMHS.Boundary.CechCharts
public import StackMHS.Boundary.ClosedDescentMHS
public import StackMHS.Boundary.Union

/-!
# Weight zero of a finite union with smooth intersections

Assuming only that the closed pieces are quasi-projective and their nonempty
scheme-theoretic intersections are smooth, the Čech cochains of path
components compute weight zero on the union. In positive degrees, the
relative map into a smooth quasi-projective ambient scheme shifts the
calculation by one. The union is allowed to be singular.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

variable {K : Type} [Field K] [Geo.Mixed] {Z Z' X : SchFT K} {ι ι' : Type} [Finite ι]
  [Finite ι'] (D : ClosedFamily Z ι) (D' : ClosedFamily Z' ι') (s : K →+* ℂ)
  [∀ k, IsQuasiProjective (D.piece k).π] [∀ k, IsQuasiProjective (D'.piece k).π]
  (sm : D.SmoothIntersections) (sm' : D'.SmoothIntersections)

/-- Weight zero of the union, computed on the actual closed-cover nerve. -/
def weightZeroEquiv (n : ℕ) : (D.cochains s).homology n ≃ₗ[ℚ] (singularMHS s n Z).W 0 :=
  D.componentEquiv s n (fun p _ => D.smooth_level p sm) (fun p _ => D.quasiProjective_level p)

theorem weightZeroEquiv_naturality (n : ℕ) (f : D.arrow ⟶ D'.arrow)
    (x : (D'.cochains s).homology n) :
    D.weightZeroEquiv s sm n
      (HomologicalComplex.homologyMap (componentPull (Sp.pt s) (Arrow.mapCechNerve f)) n x) =
      (singularPull s n f.right).weightMap 0 (D'.weightZeroEquiv s sm' n x) :=
  D.componentEquiv_naturality D' s n (fun p _ => D.smooth_level p sm)
    (fun p _ => D.quasiProjective_level p) (fun p _ => D'.smooth_level p sm')
    (fun p _ => D'.quasiProjective_level p) f x

variable (u : Z ⟶ X) [Smooth X.π] [IsQuasiProjective X.π]

/-- Positive ordinary degrees of the component complex give the shifted
relative weights. Degree zero requires including the augmentation. -/
def relativePositiveEquiv (n : ℕ) (hn : 0 < n) :
    (D.cochains s).homology n ≃ₗ[ℚ] (relativeMHS s (n + 1 : ℤ) u).W 0 :=
  (D.weightZeroEquiv s sm n).trans
    (BinaryClosedCover.shiftWeightZero s u n (n + 1) rfl (by omega))

end StackMHS.Boundary.ClosedFamily
