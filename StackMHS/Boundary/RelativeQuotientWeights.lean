module

public import StackMHS.Boundary.RelativeQuotient
public import StackMHS.Boundary.PairWeights

/-!
# Weights of compact supports on finite quotient presentations

The restriction on ordinary cohomology of two actual stacks controls
the compact-support weights. Its kernel on the top grades needs no
smoothness. If the ambient is smooth and quasi-projective, the low
weights arise from the coboundary of the boundary stack. In particular
the three weight-zero formulas hold for arbitrary singular boundaries.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Betti StackMHS.SFTStack StackMHS.MHSCat

universe w

namespace StackMHS.SFTStack

variable {B : BigFppfSite.{0}} {K : Type} [Field K] (s : K →+* ℂ) (hS : B.Contains (Sp K))

/-- The general weight bounds force vanishing in all negative degrees. -/
theorem stackNegative (Y : SFTStack.{w} B (Sp K) hS) (i : ℤ) (hi : i < 0) :
    IsZero (H s i Y) := by
  apply isZero_iff_subsingleton.mpr
  obtain ⟨hl, hu⟩ := weight_bounds s i Y
  have ht : (H s i Y).str.W (-1) = ⊤ :=
    top_unique (hu.ge.trans ((H s i Y).str.monoW (by omega)))
  have h : ∀ x : H s i Y, x = 0 := fun x =>
    hl.le (show x ∈ (H s i Y).str.W (-1) by rw [ht]; exact Submodule.mem_top)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end StackMHS.SFTStack

namespace StackMHS.MHSCat

universe u

/-- The weight inclusion at any upper bound is invertible. -/
def weightTopIso {Y : MHSCat.{u}} {m : ℤ} (h : Y.str.W m = ⊤) : (weight m).obj Y ≅ Y :=
  letI : Epi ((weightι m).app Y) := (MHSCat.epi_iff_surjective _).mpr fun x =>
    ⟨⟨x, h.ge Submodule.mem_top⟩, rfl⟩
  letI := isIso_of_mono_of_epi ((weightι m).app Y)
  asIso ((weightι m).app Y)

@[reassoc] theorem weightTopIso_naturality {Y Z : MHSCat.{u}} {m : ℤ}
    (hy : Y.str.W m = ⊤) (hz : Z.str.W m = ⊤) (f : Y ⟶ Z) :
    (weight m).map f ≫ (weightTopIso hz).hom = (weightTopIso hy).hom ≫ f :=
  (weightι m).naturality f

end StackMHS.MHSCat

namespace StackMHS.FiniteAction

variable {B : BigFppfSite.{0}} {G K : Type} [Group G] [Finite G] [Field K]
    (s : K →+* ℂ) (hS : B.Contains (Sp K))
    {U : SchFT K} [Nonempty (Compactification U)]
    (a : G →* End U) {A : Compactification U} (r : A.Action a)
    (hA : B.Contains A.ambient.X) (hD : B.Contains A.boundary.X)

/-- The highest possibly nonzero graded piece is already a kernel on
ordinary stack cohomology. No smoothness of either term is needed. -/
def stackTopGradeIso (i : ℤ) :
    (grWeight i).obj (compactlySupported s i a) ≅
      kernel ((grWeight i).map (stackBoundaryPull.{w} s i hS a r hA hD)) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).topGradeIso
    (show i - 1 + 1 = i by omega) (stack_upper.{w} s (i - 1) hS hD r.boundary)

@[reassoc] theorem stackTopGradeIso_ι (i : ℤ) :
    (stackTopGradeIso.{w} s hS a r hA hD i).hom ≫
      kernel.ι ((grWeight i).map (stackBoundaryPull.{w} s i hS a r hA hD)) =
    (grWeight i).map (stackToAmbient.{w} s i hS a r hA) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).topGradeIso_ι
    (show i - 1 + 1 = i by omega) _

/-- Compactly supported degree zero is exactly the kernel of restriction. -/
def stackSupportZeroIso :
    compactlySupported s 0 a ≅ kernel (stackBoundaryPull.{w} s 0 hS a r hA hD) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).projectionIso
    (show (-1 : ℤ) + 1 = 0 by decide) (stackNegative s hS _ (-1) (by decide))

@[reassoc] theorem stackSupportZeroIso_ι :
    (stackSupportZeroIso.{w} s hS a r hA hD).hom ≫
      kernel.ι (stackBoundaryPull.{w} s 0 hS a r hA hD) =
    stackToAmbient.{w} s 0 hS a r hA :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).projectionIso_ι
    (show (-1 : ℤ) + 1 = 0 by decide) _

variable [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]

/-- Below the ambient lower bound, compact supports are a cokernel. -/
def stackLowQuotientIso (i m : ℤ) (hm : m ≤ i) :
    cokernel ((weight m).map (stackBoundaryPull.{w} s i hS a r hA hD)) ≅
      (weight m).obj (compactlySupported s (i + 1) a) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).connectingWeightQuotientIso
    rfl m (stack_lower.{w} s (i + 1) hS hA r.ambient m (by omega))

@[reassoc] theorem π_stackLowQuotientIso (i m : ℤ) (hm : m ≤ i) :
    cokernel.π ((weight m).map (stackBoundaryPull.{w} s i hS a r hA hD)) ≫
        (stackLowQuotientIso.{w} s hS a r hA hD i m hm).hom =
      (weight m).map (stackFromBoundary.{w} s hS a r hD (show i + 1 = i + 1 from rfl)) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).π_connectingWeightQuotientIso
    (show i + 1 = i + 1 from rfl) m _

/-- For m < i the connecting map identifies Wₘ in boundary degree i
with Wₘ in compact-support degree i+1. -/
def stackLowIso (i m : ℤ) (hm : m < i) :
    (weight m).obj (H s i (stack.{w} hS hD r.boundary)) ≅
      (weight m).obj (compactlySupported s (i + 1) a) :=
  (stackCompactificationLongExact.{w} s hS a r hA hD).connectingWeightIso rfl m
    (stack_lower.{w} s i hS hA r.ambient m hm)
    (stack_lower.{w} s (i + 1) hS hA r.ambient m (by omega))

@[simp] theorem stackLowIso_hom (i m : ℤ) (hm : m < i) :
    (stackLowIso.{w} s hS a r hA hD i m hm).hom =
      (weight m).map (stackFromBoundary.{w} s hS a r hD (show i + 1 = i + 1 from rfl)) := rfl

/-- At weight i, both ordinary terms already have all their weights.
The entire cokernel of restriction in degree i identifies with Wᵢ of
compact supports in degree i+1. -/
def stackSupportCokernelIso (i : ℤ) :
    cokernel (stackBoundaryPull.{w} s i hS a r hA hD) ≅
      (weight i).obj (compactlySupported s (i + 1) a) :=
  let f := stackBoundaryPull.{w} s i hS a r hA hD
  let hu := stack_upper.{w} s i hS hA r.ambient
  let hd := stack_upper.{w} s i hS hD r.boundary
  (cokernel.mapIso ((weight i).map f) f (weightTopIso hu) (weightTopIso hd)
    (weightTopIso_naturality hu hd f)).symm ≪≫
      stackLowQuotientIso.{w} s hS a r hA hD i i le_rfl

@[reassoc] theorem π_stackSupportCokernelIso (i : ℤ) :
    cokernel.π (stackBoundaryPull.{w} s i hS a r hA hD) ≫
        (stackSupportCokernelIso.{w} s hS a r hA hD i).hom =
      (weightTopIso (stack_upper.{w} s i hS hD r.boundary)).inv ≫
        (weight i).map (stackFromBoundary.{w} s hS a r hD (show i + 1 = i + 1 from rfl)) := by
  rw [stackSupportCokernelIso, Iso.trans_hom, Iso.symm_hom, cokernel.mapIso_inv,
    cokernel.map, cokernel.π_desc_assoc, Category.assoc, π_stackLowQuotientIso]

/-- The identification is induced by the actual connecting homomorphism,
without changing the sign or rescaling components. -/
@[reassoc] theorem stackSupportCokernelIso_π_ι (i : ℤ) :
    cokernel.π (stackBoundaryPull.{w} s i hS a r hA hD) ≫
        (stackSupportCokernelIso.{w} s hS a r hA hD i).hom ≫
        (weightι i).app (compactlySupported s (i + 1) a) =
      stackFromBoundary.{w} s hS a r hD (show i + 1 = i + 1 from rfl) := by
  let f := stackFromBoundary.{w} s hS a r hD (show i + 1 = i + 1 from rfl)
  have t : (weight i).map f ≫ (weightι i).app (compactlySupported s (i + 1) a) =
      (weightTopIso (stack_upper.{w} s i hS hD r.boundary)).hom ≫ f := (weightι i).naturality f
  rw [← Category.assoc, π_stackSupportCokernelIso, Category.assoc, t, Iso.inv_hom_id_assoc]

/-- The cokernel of ordinary degree-zero restriction computes the
weight-zero substructure of compact supports in degree one. -/
abbrev stackSupportOneIso :
    cokernel (stackBoundaryPull.{w} s 0 hS a r hA hD) ≅
      (weight 0).obj (compactlySupported s 1 a) :=
  stackSupportCokernelIso.{w} s hS a r hA hD 0

/-- Specialization of the low-weight isomorphism to every positive
boundary degree, without any regularity assumption on the boundary. -/
abbrev stackSupportWeightZeroIso (i : ℤ) (hi : 0 < i) :
    (weight 0).obj (H s i (stack.{w} hS hD r.boundary)) ≅
      (weight 0).obj (compactlySupported s (i + 1) a) :=
  stackLowIso.{w} s hS a r hA hD i 0 hi

section SmoothBoundary

variable [Smooth A.boundary.π] [IsQuasiProjective A.boundary.π]

include hS r hA hD in
/-- With smooth boundary, the only possible weights of compact supports
in degree i+1 are i and i+1. -/
theorem stackSupport_two_weights (i : ℤ) :
    (compactlySupported s (i + 1) a).str.W (i - 1) = ⊥ ∧
      (compactlySupported s (i + 1) a).str.W (i + 1) = ⊤ := by
  refine ⟨(isZero_weight_iff _ _).mp ?_, (support_weights s _ a).2⟩
  have h := (isZero_weight_iff _ _).mpr
    (stack_lower.{0} s i hS hD r.boundary (i - 1) (by omega))
  exact h.of_iso (stackLowIso.{0} s hS a r hA hD i (i - 1) (by omega)).symm

/-- The lower of these two grades is the full cokernel in the preceding
degree, complementary to the kernel description of the upper grade. -/
def stackSupportLowerGradeIso (i : ℤ) :
    cokernel (stackBoundaryPull.{w} s i hS a r hA hD) ≅
      (grWeight i).obj (compactlySupported s (i + 1) a) :=
  let Y := compactlySupported s (i + 1) a
  letI : IsIso ((grWeightπ i).app Y) :=
    (weightSequence_shortExact i Y).isIso_g_iff.mpr
      ((isZero_weight_iff Y (i - 1)).mpr (stackSupport_two_weights s hS a r hA hD i).1)
  stackSupportCokernelIso.{w} s hS a r hA hD i ≪≫ asIso ((grWeightπ i).app Y)

end SmoothBoundary

end StackMHS.FiniteAction
