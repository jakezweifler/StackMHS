module

public import StackMHS.Hodge.FiniteAction
public import StackMHS.Boundary.ActionNerve

/-!
# Boundary homology from any presentation of a finite quotient

Transport the comparison to the localized category of groupoid schemes.
A geometric presentation isomorphism suffices. In particular, the
identity gives the actual action groupoid of the constant group scheme.
The hypotheses on the compactification and the perfect equivariant
Tate pairing concern the scheme, as in `OrbitComparison`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS

namespace FiniteAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    (i : ℤ) {U : SchFT K} (a : G →* End U)
    {P Q : Presentation.Localized (Sp K)}

/-- Compute the MHS using a localized identification with the action presentation. -/
def localizedIso (u : (Presentation.project _).obj (presentation a) ≅ P) :
    (Presentation.localized s i).obj (op P) ≅ MHSCat.of (singularInvariants s i a) :=
  (Presentation.localized s i).mapIso u.op ≪≫ invariantsIso s i a

theorem localizedIso_trans (u : (Presentation.project _).obj (presentation a) ≅ P)
    (v : P ≅ Q) :
    localizedIso s i a (u ≪≫ v) =
      (Presentation.localized s i).mapIso v.op ≪≫ localizedIso s i a u := by
  apply Iso.ext
  change (Presentation.localized s i).map (u.hom ≫ v.hom).op ≫ _ =
    (Presentation.localized s i).map v.hom.op ≫ (Presentation.localized s i).map u.hom.op ≫ _
  rw [op_comp, Functor.map_comp, Category.assoc]

end FiniteAction

namespace Boundary.ClosedFamily.LabelAction

open Compactified (supports EquivariantPairing)

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* End U)
    {P : Presentation.Localized (Sp K)}
    (u : (Presentation.project _).obj (FiniteAction.presentation a) ≅ P)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
    (p : MHS.Hom ((schemeMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
    (he : EquivariantPairing s A a d k p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Compare a class via the action presentation and its invariant class on U. -/
def presentationComparison :
    (Presentation.localized s (2 * (d : ℤ) - k - 1)).obj (op P) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  (b.orbitComparison s A a e sm d k hk p).comp
    (MHSCat.hom (FiniteAction.localizedIso s (2 * (d : ℤ) - k - 1) a u).hom).toLinearMap

include he hp in
theorem presentationComparison_surjective :
    Function.Surjective (b.presentationComparison s A a u e sm d k hk p) :=
  (b.orbitComparison_surjective s A a e sm d k hk p he hp).comp
    ((MHSCat.isIso_iff_bijective (FiniteAction.localizedIso s _ a u).hom).mp
      (by infer_instance)).surjective

include he hp in
theorem presentationComparison_ker :
    LinearMap.ker (b.presentationComparison s A a u e sm d k hk p) =
      ((Presentation.localized s (2 * (d : ℤ) - k - 1)).obj (op P)).str.W (2 * (d : ℤ) - 1) := by
  unfold presentationComparison
  rw [LinearMap.ker_comp, b.orbitComparison_ker s A a e sm d k hk p he hp]
  exact MHSCat.iso_comap_weight (FiniteAction.localizedIso s _ a u) _

/-- The same comparison identifies the top weight with orbit homology. -/
def presentationTopWeightEquiv :
    Filtered.Graded ((Presentation.localized s (2 * (d : ℤ) - k - 1)).obj (op P)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  ((MHSCat.grWeight (2 * (d : ℤ)) ⋙ MHSCat.forget).mapIso
    (FiniteAction.localizedIso s (2 * (d : ℤ) - k - 1) a u)).toLinearEquiv.trans
    (b.orbitTopWeightEquiv s A a e sm d k hk p he hp)

end Boundary.ClosedFamily.LabelAction

end StackMHS
