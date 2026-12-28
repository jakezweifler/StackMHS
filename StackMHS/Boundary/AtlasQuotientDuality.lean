module

public import StackMHS.Boundary.AtlasDuality
public import StackMHS.Boundary.RelativeGroupoid
public import StackMHS.Boundary.FiniteAveraging
public import StackMHS.Duality.Filtered

/-!
# Duality on normal crossings pairs presented by a finite action

We first descend the scheme pairing through the actual two invariant
subspaces. Then a comparison in each localization transports the pairing
to an NC atlas, without choosing an ordering of the irreducible components
or an action on a set of global branch labels.

Here the existence of a finite action model is an additional geometric
hypothesis. In general it does not follow from the DM condition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas
open Betti

variable {G : Type} [Group G] [Finite G] {U : SchFT ℂ} [Smooth U.π]
    {a : G →* End U} {X : Compactification U}
    (r : X.Action a) {d : ℕ} (hd : ∀ x : U.X, U.π.rdim x = d)
    {i m : ℤ} (h : i + m = 2 * (d : ℤ))

section Fixed
variable [Nonempty (Compactification U)] (a : G →* End U)

/-- Trace of cup product on the invariant parts. We use the trace on the
chosen scheme atlas. It is invariant under the action. -/
def invariantTrace :
    MHS.Hom ((singularInvariants (RingHom.id ℂ) i a).tensor
      (compactInvariants (RingHom.id ℂ) m a)) (MHS.tate (-(d : ℤ))) :=
  (poincareMHS (RingHom.id ℂ) U h hd).invariantPairing _ _
    (singularAction_isSub _ _ a) (compactAction_isSub _ _ a)

theorem invariantTrace_perfect :
    (TensorProduct.curry (invariantTrace hd h a).toLinearMap).IsPerfPair := by
  apply MHS.Hom.isPerfPair_invariantPairing
    (singularAction (RingHom.id ℂ) i a) (compactAction (RingHom.id ℂ) m a)
    (poincareMHS (RingHom.id ℂ) U h hd) _ _ _ (poincareMHS_perfect _ _ h hd)
  intro g x y
  rw [poincareMHS_apply, poincareMHS_apply]
  exact poincarePairing_invariant _ U h hd a g x y

end Fixed

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (e : (Presentation.project _).obj (FiniteAction.presentation a) ≅
      (Presentation.project _).obj A.interior)
    (c : (Presentation.Pair.project _).obj r.presentationPair ≅ A.localizedPair)

/-- The filtered pairing on the presented stack pair, via a finite action model. -/
def quotientTrace :
    MHS.Hom ((A.ordinary i).str.tensor (A.stackRelative m).str) (MHS.tate (-(d : ℤ))) :=
  letI : Nonempty (Compactification U) := ⟨X⟩
  (invariantTrace hd h a).comp
    ((MHSCat.hom (FiniteAction.viaPresentation (RingHom.id ℂ) i a e).hom).tensor
      (MHSCat.hom (r.viaPresentationPair (RingHom.id ℂ) m c).hom))

theorem quotientTrace_perfect :
    (TensorProduct.curry (A.quotientTrace r hd h e c).toLinearMap).IsPerfPair := by
  let : Nonempty (Compactification U) := ⟨X⟩
  have := invariantTrace_perfect hd h a
  let u := FiniteAction.viaPresentation (RingHom.id ℂ) i a e
  let v := r.viaPresentationPair (RingHom.id ℂ) m c
  exact LinearMap.IsPerfPair.compl₁₂
    (TensorProduct.curry (invariantTrace hd h a).toLinearMap)
    (MHSCat.forget.mapIso u).toLinearEquiv (MHSCat.forget.mapIso v).toLinearEquiv

/-- Rational duality with the relative cohomology of the compactified pair. -/
def quotientPoincare :
    A.ordinary i ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  letI := A.quotientTrace_perfect r hd h e c
  LinearEquiv.ofBijective (TensorProduct.curry (A.quotientTrace r hd h e c).toLinearMap)
    (LinearMap.IsPerfPair.bijective_left _)

/-- The same isomorphism, including the Tate twist. -/
def quotientPoincareIso :
    A.ordinary i ≅ MHSCat.of ((A.stackRelative m).str.dual.twist (-(d : ℤ))) where
  hom := (A.quotientTrace r hd h e c).curryTate
  inv := (A.quotientTrace r hd h e c).curryTateInv (A.quotientTrace_perfect r hd h e c)
  hom_inv_id := MHS.Hom.curryTateInv_comp _ _
  inv_hom_id := MHS.Hom.curryTate_comp _ _

theorem quotientPoincareIso_linear :
    (MHSCat.hom (A.quotientPoincareIso r hd h e c).hom).toLinearMap =
      (A.quotientPoincare r hd h e c).toLinearMap := rfl

section Boundary

variable [Smooth A.groupoid.objects.hom] (k : ℤ) (hk : -1 ≤ k)
    (hi : i + k + 1 = 2 * (d : ℤ))

/-- Dual to the inclusion of the weight-zero part, with no action on a set of labels. -/
def quotientBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    A.ordinary i →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  A.dualInjection k hk (A.quotientTrace r hd
    (show i + (k+1) = 2 * (d : ℤ) from (add_assoc i k 1).symm.trans hi) e c)

theorem quotientBoundary_surjective :
    Function.Surjective (A.quotientBoundary r hd e c k hk hi) :=
  A.dualInjection_surjective k hk _ (A.quotientTrace_perfect r hd _ e c)

theorem quotientBoundary_ker :
    LinearMap.ker (A.quotientBoundary r hd e c k hk hi) =
      (A.ordinary i).str.W (2 * (d : ℤ) - 1) :=
  A.dualInjection_ker k hk _ (A.quotientTrace_perfect r hd _ e c)

end Boundary
end StackMHS.Boundary.NCAtlas
