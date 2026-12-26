module

public import StackMHS.Boundary.ClosedFamily
public import StackMHS.Descent.Scheme

/-!
# Čech descent for arbitrary finite closed covers

A simplex lifts to a vertex of a Čech nerve exactly when it lifts to the
cover. On the augmented cochain diagram this identifies the kernel at the
base with the acyclic kernel from the closed-cover calculation. The remaining
rows are exact for every Čech nerve of spaces. Since analytic fibers preserve
finite limits, this gives descent in every degree on the actual simplicial
scheme of the closed cover.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialBetti StackMHS.Descent.SimplicialCell

namespace StackMHS.Boundary

namespace ClosedCover

open CechZero CechRows

variable {B E : TopCat.{0}} (p : E ⟶ B) {A : Type} [AddCommGroup A] {i : ℤ}

/-- The base projection of the space of Čech vertices kills exactly the
same singular cochains as the original arrow. -/
theorem edge_zero (x : (cochain A B).E i) :
    (edge (singular A) (diagram p)).f i x = 0 ↔ (pull A p.hom).f i x = 0 := by
  change (pull A (base p 0).hom).f i x = 0 ↔ _
  constructor
  · intro h
    have hc : (base p 0).hom.comp (CechZero.vertex p).hom = p.hom :=
      congrArg TopCat.Hom.hom (vertex_base p)
    rw [← hc, pull_comp, Cx.Hom.comp_f, AddMonoidHom.comp_apply, h, map_zero]
  · intro h
    have hc : p.hom.comp (proj p 0 0).hom = (base p 0).hom :=
      congrArg TopCat.Hom.hom (proj_comp p 0 0)
    rw [← hc, pull_comp, Cx.Hom.comp_f, AddMonoidHom.comp_apply, h, map_zero]

end ClosedCover

namespace ClosedFamily

open ClosedCover

variable {S : Scheme.{0}} {Z : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (s : S.pt ℂ)

/-- Geometric realization of the cover arrow. -/
abbrev an := (SFT.anFunctor s).map D.arrow.hom

/-- The edge kernel for the realized Čech nerve. -/
theorem edgeKernelAcyclic (A : Type) [AddCommGroup A] :
    EdgeKernelAcyclic (CechRows.singular A) (CechRows.diagram (D.an s)) := by
  intro i j e x hx h
  obtain ⟨y, hy, hv⟩ := D.primitive s (A := A) e x hx ((edge_zero (D.an s) _).mp h)
  exact ⟨y, hy, (edge_zero (D.an s) _).mpr hv⟩

variable (R : Type) [Ring R] (i : ℤ)

/-- The actual Čech comparison of singular cohomology is bijective. -/
theorem bijective_comparison :
    Function.Bijective (comparisonS (SFT.anFunctor s) R i D.arrow.augmentedCechNerve) := by
  let e := Realization.cechIso (SFT.anFunctor s) D.arrow
  exact bijective_comparisonS _ _ _ _
    (Realization.rowExact_realize _ _ _ (Realization.rowExact_iso _ e
      (CechRows.rowExact (D.an s) R)))
    (Realization.kernelAcyclic_realize _ _ _ (Realization.kernelAcyclic_iso _ e
      (D.edgeKernelAcyclic s R)))

/-- Descent as a linear equivalence, with the original geometric cohomology
on the left and the stabilized simplicial cohomology on the right. -/
def cechEquiv : cohom R (Z.pt s) i ≃ₗ[R] HB s R D.arrow.cechNerve i :=
  LinearEquiv.ofBijective (comparisonS _ _ _ _) (D.bijective_comparison s R i)

@[simp] theorem cechEquiv_apply (x : cohom R (Z.pt s) i) :
    D.cechEquiv s R i x = comparisonS (SFT.anFunctor s) R i D.arrow.augmentedCechNerve x := rfl

end ClosedFamily

end StackMHS.Boundary
