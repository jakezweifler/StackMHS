module

public import StackMHS.Hodge.Cell

/-!
# Suspension of formal cells in mixed Hodge structures

With the chain grading on cells, shifting by d identifies Hⁱ(X[d]) with
Hʲ(X) for d+j=i. This reindexes the complex and preserves both filtrations.
The comparison is natural in the cell. The rational coefficient comparison
is independent of the geometric opposition theorem.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace StackMHS.Betti

variable {d i j : ℤ}

theorem complexifyHB_shiftB {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ)
    (h : d + j = i) (x : ℂ ⊗[ℚ] (X.shift d).HB s ℚ i) :
    complexifyHB X s j ((X.shiftB s ℚ h).toLinearMap.baseChange ℂ x) =
      X.shiftB s ℂ h (complexifyHB (X.shift d) s i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.baseChange_tmul, complexifyHB_tmul, map_smul]
    exact congrArg (z • ·)
      (X.shiftS_postS (SFT.anFunctor s) ℚ h (algebraMap ℚ ℂ).toAddMonoidHom y).symm
  | add _ _ hx hy => simp only [map_add, hx, hy]

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  (X : Cell (SchFT K)) (h : d + j = i)

/-- Reindex cohomology under a cell shift, preserving the MHS. -/
def cellShift : MHS.Hom (cellMHS (X.shift d) s i) (cellMHS X s j) :=
  cellMap s i (X.shiftB (Sp.pt s) ℚ h).toLinearMap (X.shiftB (Sp.pt s) ℂ h).toLinearMap
    (complexifyHB_shiftB X (Sp.pt s) h)
    (fun _ => Submodule.map_le_iff_le_comap.mpr fun x hx =>
      (Cell.shiftB_mem_W_iff h x).mpr hx)
    (Cell.mapsHodge_shiftB X s h).mapF

@[simp]
theorem cellShift_toLinearMap :
    (cellShift s X h).toLinearMap = (X.shiftB (Sp.pt s) ℚ h).toLinearMap := rfl

/-- The actual Betti shift map is an isomorphism of mixed Hodge structures. -/
def cellShiftIso : MHSCat.of (cellMHS (X.shift d) s i) ≅ MHSCat.of (cellMHS X s j) :=
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (cellShift s X h))
    (X.shiftB (Sp.pt s) ℚ h).bijective
  asIso (MHSCat.ofHom (cellShift s X h))

@[simp]
theorem cellShiftIso_hom : (cellShiftIso s X h).hom = MHSCat.ofHom (cellShift s X h) := rfl

/-- The inverse map uses the original inverse shift on Betti cohomology. -/
theorem cellShiftIso_inv_apply (x : X.HB (Sp.pt s) ℚ j) :
    (MHSCat.hom (cellShiftIso s X h).inv).toLinearMap x = (X.shiftB (Sp.pt s) ℚ h).symm x := by
  apply (X.shiftB (Sp.pt s) ℚ h).injective
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun f => (MHSCat.hom f).toLinearMap x) (cellShiftIso s X h).inv_hom_id

variable {X} {Y : Cell (SchFT K)}

theorem cellShift_natural (f : X ⟶ Y) :
    (cellShift s X h).comp (cellPull s i (Cell.shiftMap f d)) =
      (cellPull s j f).comp (cellShift s Y h) :=
  MHS.Hom.ext (LinearMap.ext (Cell.shiftS_pullS (SFT.anFunctor (Sp.pt s)) ℚ h f))

/-- The shift comparison as a natural isomorphism of cohomology functors. -/
def cellShiftNatIso :
    (Cell.shifting (SchFT K) d).op ⋙ cellFunctor s i ≅ cellFunctor s j :=
  NatIso.ofComponents (fun X => cellShiftIso s X.unop h) (fun f => by
    apply MHSCat.hom_ext
    exact congrArg MHS.Hom.toLinearMap (cellShift_natural s h f.unop))

end StackMHS.Betti
