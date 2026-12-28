module

public import StackMHS.Boundary.CoefficientHomotopy
public import StackMHS.Boundary.Row

/-!
# Signed averaging as a homotopy in mixed Hodge structures

For a row of mixed Hodge structures with all reindexing maps, including
the diagonals, the universal homotopy operators are finite rational sums
of Hodge morphisms. Thus the sign subcomplex of `BranchRow` is a deformation
retract in mixed Hodge structures, and all cohomology comparisons respect
the filtrations.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

universe u

namespace StackMHS.Boundary

/-- A covariant diagram of mixed Hodge structures on all finite sets. -/
structure HodgeCoefficientDiagram where
  obj : ℕ → MHSCat.{u}
  map {m n : ℕ} : (Fin m → Fin n) → MHS.Hom (obj m).str (obj n).str
  map_id {n : ℕ} (x : obj n) : map id x = x
  map_comp {l m n : ℕ} (f : Fin l → Fin m) (g : Fin m → Fin n) (x : obj l) :
    map g (map f x) = map (g ∘ f) x

namespace HodgeCoefficientDiagram

open Branches TupleDiagram

variable (D : HodgeCoefficientDiagram.{u}) {n : ℕ}

/-- Forget the filtration on each coefficient space. -/
abbrev rational : CoefficientDiagram.{u} where
  obj n := ModuleCat.of ℚ (D.obj n)
  map f := (D.map f).toLinearMap
  map_id := D.map_id
  map_comp := D.map_comp

/-- Restrict to injections to recover the signed row of mixed Hodge structures. -/
abbrev branchRow : BranchRow.{u} where
  obj := D.obj
  map f := D.map f
  map_refl := D.map_id
  map_trans f g := D.map_comp f g

theorem rational_d (x : D.obj n) :
    D.rational.d n x = D.branchRow.faceSum n x := by
  rw [CoefficientDiagram.d_apply, BranchRow.faceSum_apply]
  rfl

/-- The two sign conventions agree by inversion in the symmetric group. -/
theorem rational_average (x : D.obj n) :
    D.rational.average n x = D.branchRow.projector n x := by
  rw [CoefficientDiagram.average_apply, BranchRow.projector_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  change permSign σ • D.map σ x = permSign σ⁻¹ • D.map σ x
  rw [permSign_inv]

theorem rational_alternating (n : ℕ) :
    D.rational.alternating n = D.branchRow.alternating n := by
  ext x
  rw [CoefficientDiagram.mem_alternating]
  rfl

theorem projector_faceSum (x : D.obj n) :
    D.branchRow.projector (n + 1) (D.branchRow.faceSum n x) =
      D.branchRow.faceSum n (D.branchRow.projector n x) := by
  rw [← rational_average, ← rational_d, ← rational_d, ← rational_average,
    CoefficientDiagram.average_d]

/-- The sum of reindexing maps specified by the universal operation, in MHS. -/
def operate (H : Op n) : MHS.Hom (D.obj (n + 1)).str (D.obj n).str :=
  ∑ f : Fin (n + 1) → Fin n, H (Pi.single f 1) • D.map f

theorem rational_operate (H : Op n) :
    D.rational.operate H = (D.operate H).toLinearMap := by
  change D.rational.operate H = MHS.Hom.toLinearMapₗ (D.operate H)
  rw [operate, map_sum]
  simp only [map_smul]
  rfl

theorem homotopy_zero (x : D.obj 0) :
    D.branchRow.projector 0 x = D.operate (operator 0) (D.branchRow.faceSum 0 x) + x := by
  have h := D.rational.homotopy_zero x
  rw [rational_average, rational_operate, rational_d] at h
  exact h

theorem homotopy_succ (x : D.obj (n + 1)) :
    D.branchRow.projector (n + 1) x =
      D.operate (operator (n + 1)) (D.branchRow.faceSum (n + 1) x) +
      D.branchRow.faceSum n (D.operate (operator n) x) + x := by
  have h := D.rational.homotopy_succ x
  rw [rational_average, rational_operate, rational_d, rational_d, rational_operate] at h
  exact h

/-- The complex of full powers in mixed Hodge structures. -/
abbrev ordinary : CochainComplex MHSCat.{u} ℕ :=
  CochainComplex.of D.obj (fun n => MHSCat.ofHom (D.branchRow.faceSum n))
    (fun n => MHSCat.hom_ext (congrArg MHS.Hom.toLinearMap (D.branchRow.faceSum_sq n)))

@[simp] theorem ordinary_d (n : ℕ) :
    D.ordinary.d n (n + 1) = MHSCat.ofHom (D.branchRow.faceSum n) :=
  CochainComplex.of_d D.obj (fun i => MHSCat.ofHom (D.branchRow.faceSum i)) n

def inclusion : D.branchRow.cochains ⟶ D.ordinary :=
  HomologicalComplex.Hom.mk (fun n => MHSCat.ofHom (D.branchRow.inclusion n)) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    rw [BranchRow.cochains_d, ordinary_d]
    exact (D.branchRow.inclusion_differential i).symm)

/-- The normalized signed projection is a cochain map of mixed Hodge structures. -/
def projection : D.ordinary ⟶ D.branchRow.cochains :=
  HomologicalComplex.Hom.mk (fun n => MHSCat.ofHom (D.branchRow.projection n)) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    rw [BranchRow.cochains_d, ordinary_d]
    exact MHSCat.hom_ext (LinearMap.ext fun x => Subtype.ext (D.projector_faceSum x).symm))

@[simp] theorem inclusion_projection : D.inclusion ≫ D.projection = 𝟙 _ := by
  ext n : 1
  exact D.branchRow.projection_inclusion n

/-- Both parts of the deformation retraction are internal to mixed Hodge structures. -/
def averageHomotopy : Homotopy (D.projection ≫ D.inclusion) (𝟙 _) :=
  CoefficientDiagram.cochainHomotopy _ _ (fun n => MHSCat.ofHom (D.operate (operator n))) (by
    rw [ordinary_d]
    exact MHSCat.hom_ext (LinearMap.ext D.homotopy_zero)) (by
    intro n
    rw [ordinary_d, ordinary_d]
    exact MHSCat.hom_ext (LinearMap.ext D.homotopy_succ))

def signedHomotopyEquiv : HomotopyEquiv D.branchRow.cochains D.ordinary where
  hom := D.inclusion
  inv := D.projection
  homotopyHomInvId := Homotopy.ofEq D.inclusion_projection
  homotopyInvHomId := D.averageHomotopy

/-- The sign substructures give canonically isomorphic cohomology as MHS. -/
def signedIso (n : ℕ) : D.branchRow.cochains.homology n ≅ D.ordinary.homology n :=
  D.signedHomotopyEquiv.toHomologyIso n

theorem quasiIso_inclusion : QuasiIso D.inclusion where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (D.signedIso n).isIso_hom

end HodgeCoefficientDiagram

end StackMHS.Boundary
