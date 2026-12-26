module

public import StackMHS.Hodge.LongExact
public import StackMHS.Weights.Purity

/-!
# Reading relative cohomology from the long exact sequence

For a long exact sequence A → B → C → A[1], describe A in the
vanishing ranges of B or C. Here A is typically a compact-support group,
B the ordinary cohomology of a compactification, and C the ordinary
cohomology of the boundary. The statements live in rational MHS and
apply as well to each weight step and grade.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.MHSCat.LongExact

variable {A B C : ℤ → MHSCat.{u}} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}
    {δ : ∀ ⦃i j⦄, i + 1 = j → (C i ⟶ A j)}
    (he : LongExact f g δ) {i j : ℤ} (e : i + 1 = j)

include he

/-- Keep the induced MHS on the terms of the weight sequence. -/
theorem weightLES (m : ℤ) :
    LongExact (fun i => (MHSCat.weight m).map (f i))
      (fun i => (MHSCat.weight m).map (g i))
      (fun {_ _} h => (MHSCat.weight m).map (δ h)) :=
  he.weight m

/-- Likewise for each graded piece. -/
theorem grWeightLES (m : ℤ) :
    LongExact (fun i => (MHSCat.grWeight m).map (f i))
      (fun i => (MHSCat.grWeight m).map (g i))
      (fun {_ _} h => (MHSCat.grWeight m).map (δ h)) :=
  he.grWeight m

include e

theorem projection_mono (hc : IsZero (C i)) : Mono (f j) :=
  (consecutive_exact (δ e) (f j) (he.left e)).mono_g (hc.eq_of_src _ _)

theorem connecting_mono (hi : IsZero (B i)) : Mono (δ e) :=
  (consecutive_exact (g i) (δ e) (he.right e)).mono_g (hi.eq_of_src _ _)

theorem connecting_epi (hj : IsZero (B j)) : Epi (δ e) :=
  (consecutive_exact (δ e) (f j) (he.left e)).epi_f (hj.eq_of_tgt _ _)

/-- The connecting map is an isomorphism if the ambient vanishes
in two consecutive degrees. -/
def connectingIso (hi : IsZero (B i)) (hj : IsZero (B j)) : C i ≅ A j :=
  letI := he.connecting_mono e hi
  letI := he.connecting_epi e hj
  letI := isIso_of_mono_of_epi (δ e)
  asIso (δ e)

@[simp] theorem connectingIso_hom (hi : IsZero (B i)) (hj : IsZero (B j)) :
    (he.connectingIso e hi hj).hom = δ e := rfl

/-- When the preceding boundary group vanishes, relative projection
exhibits the kernel of restriction. -/
def projectionIsKernel (hc : IsZero (C i)) :
    IsLimit (KernelFork.ofι (f j) (consecutive (f j) (g j) (he.mid j)).zero) := by
  let S := consecutive (f j) (g j) (he.mid j)
  have hs : S.Exact := consecutive_exact _ _ _
  have : Mono S.f := he.projection_mono e hc
  exact hs.fIsKernel

def projectionIso (hc : IsZero (C i)) : A j ≅ kernel (g j) :=
  (he.projectionIsKernel e hc).conePointUniqueUpToIso (limit.isLimit (parallelPair (g j) 0))

@[reassoc (attr := simp)] theorem projectionIso_ι (hc : IsZero (C i)) :
    (he.projectionIso e hc).hom ≫ kernel.ι (g j) = f j :=
  IsLimit.conePointUniqueUpToIso_hom_comp (he.projectionIsKernel e hc)
    (limit.isLimit (parallelPair (g j) 0)) WalkingParallelPair.zero

/-- The connecting homomorphism computes relative cohomology as the
cokernel of restriction when the next ambient group vanishes. -/
def connectingIsCokernel (hj : IsZero (B j)) :
    IsColimit (CokernelCofork.ofπ (δ e) (consecutive (g i) (δ e) (he.right e)).zero) := by
  let S := consecutive (g i) (δ e) (he.right e)
  have hs : S.Exact := consecutive_exact _ _ _
  have : Epi S.g := he.connecting_epi e hj
  exact hs.gIsCokernel

def connectingQuotientIso (hj : IsZero (B j)) : cokernel (g i) ≅ A j :=
  (cokernelIsCokernel (g i)).coconePointUniqueUpToIso (he.connectingIsCokernel e hj)

@[reassoc (attr := simp)] theorem π_connectingQuotientIso (hj : IsZero (B j)) :
    cokernel.π (g i) ≫ (he.connectingQuotientIso e hj).hom = δ e :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (he.connectingIsCokernel e hj) WalkingParallelPair.one

/-- If the boundary has weights at most i in degree i, the top grade
in relative degree i+1 is the kernel on the two ordinary top grades.
There is no lower bound assumption on either ordinary group. -/
def topGradeIso (hc : (C i).str.W i = ⊤) :
    (MHSCat.grWeight j).obj (A j) ≅ kernel ((MHSCat.grWeight j).map (g j)) :=
  (he.grWeightLES j).projectionIso e ((isZero_grWeight_iff _ _).mpr (by
    rw [show j - 1 = i by omega, hc]
    exact top_unique (hc.ge.trans ((C i).str.monoW (by omega)))))

@[reassoc (attr := simp)] theorem topGradeIso_ι (hc : (C i).str.W i = ⊤) :
    (he.topGradeIso e hc).hom ≫ kernel.ι ((MHSCat.grWeight j).map (g j)) =
      (MHSCat.grWeight j).map (f j) :=
  (he.grWeightLES j).projectionIso_ι e _

/-- Low relative weights are the corresponding boundary weights shifted
by one in cohomological degree. -/
def connectingWeightIso (m : ℤ) (hi : (B i).str.W m = ⊥) (hj : (B j).str.W m = ⊥) :
    (MHSCat.weight m).obj (C i) ≅ (MHSCat.weight m).obj (A j) :=
  (he.weightLES m).connectingIso e ((isZero_weight_iff _ _).mpr hi)
    ((isZero_weight_iff _ _).mpr hj)

@[simp] theorem connectingWeightIso_hom (m : ℤ)
    (hi : (B i).str.W m = ⊥) (hj : (B j).str.W m = ⊥) :
    (he.connectingWeightIso e m hi hj).hom = (MHSCat.weight m).map (δ e) := rfl

/-- At the first possible weight of the preceding ambient term one has
to quotient by its restriction to the boundary. -/
def connectingWeightQuotientIso (m : ℤ) (hj : (B j).str.W m = ⊥) :
    cokernel ((MHSCat.weight m).map (g i)) ≅ (MHSCat.weight m).obj (A j) :=
  (he.weightLES m).connectingQuotientIso e ((isZero_weight_iff _ _).mpr hj)

@[reassoc (attr := simp)] theorem π_connectingWeightQuotientIso (m : ℤ)
    (hj : (B j).str.W m = ⊥) :
    cokernel.π ((MHSCat.weight m).map (g i)) ≫ (he.connectingWeightQuotientIso e m hj).hom =
      (MHSCat.weight m).map (δ e) :=
  (he.weightLES m).π_connectingQuotientIso e _

end StackMHS.MHSCat.LongExact
