module

public import StackMHS.Boundary.AtlasCoefficientsPull
public import StackMHS.Boundary.CoefficientHomotopyMHS
public import StackMHS.Geometry.Mixed
public import StackMHS.Hodge.Simplicial

/-!
# Signed cohomology rows of the normalization resolution

Apply stable simplicial Betti cohomology in the atlas direction. The
cochain differential in the branch direction is the augmentation in
arity zero and the alternating sum of the normalization Čech faces
thereafter. Arbitrary relabellings and diagonals induce Hodge morphisms,
so the inclusion of the sign subspaces is a homotopy equivalence in MHS.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ) (q : ℤ) {m n : ℕ}

/-- The full coefficient diagram on the actual simplicial schemes of the atlas. -/
def coefficients : HodgeCoefficientDiagram.{0} where
  obj n := (Betti.simplicialFunctor s q).obj (op (A.fullLevel n))
  map f := MHSCat.hom ((Betti.simplicialFunctor s q).map (A.fullPull f).op)
  map_id x := by rw [fullPull_id, op_id, (Betti.simplicialFunctor s q).map_id]; rfl
  map_comp f g x := by rw [← fullPull_comp, op_comp, (Betti.simplicialFunctor s q).map_comp]; rfl

theorem coefficients_obj_zero :
    (A.coefficients s q).obj 0 = (Betti.simplicialFunctor s q).obj (op A.ambient) := rfl

theorem coefficients_obj_succ (n : ℕ) :
    (A.coefficients s q).obj (n + 1) =
      (Betti.simplicialFunctor s q).obj (op (A.resolution _⦋n⦌)) := rfl

theorem coefficients_map (f : Fin m → Fin n) :
    (A.coefficients s q).map f = Betti.simplicialPull s q (A.fullPull f) := rfl

theorem coefficients_augmentation :
    (A.coefficients s q).branchRow.faceSum 0 =
      Betti.simplicialPull s q (A.toAmbient (op ⦋0⦌)) := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro x
  rw [BranchRow.faceSum_apply, Fin.sum_univ_one]
  simp only [Branches.faceSign, Fin.val_zero, pow_zero, one_smul]
  rfl

/-- In positive arity the differential uses the original Čech face maps. -/
theorem coefficients_faces (n : ℕ) :
    (A.coefficients s q).branchRow.faceSum (n + 1) =
      ∑ i : Fin (n + 2), Branches.faceSign i • Betti.simplicialPull s q (A.resolution.δ i) := by
  unfold BranchRow.faceSum
  rfl

/-- Passing to the sign substructures preserves cohomology in MHS. -/
def signedRowIso (n : ℕ) :
    (A.coefficients s q).branchRow.cochains.homology n ≅
      (A.coefficients s q).ordinary.homology n :=
  (A.coefficients s q).signedIso n

theorem quasiIso_signedRow : QuasiIso (A.coefficients s q).inclusion :=
  (A.coefficients s q).quasiIso_inclusion

end StackMHS.Boundary.NCAtlas
