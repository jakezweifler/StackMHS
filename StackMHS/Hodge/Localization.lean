module

public import StackMHS.Geometry.Localization
public import StackMHS.Hodge.OpenPush
public import StackMHS.Hodge.Triple

/-!
# Compactly supported localization in rational mixed Hodge structures

For an open U ⊂ X and closed complement Z, the exact sequence
H_cⁱ(U) → H_cⁱ(X) → H_cⁱ(Z) → H_cⁱ⁺¹(U) uses extension by zero and
proper pullback. We transport the triple sequence of a compactification
of X along two compactification comparisons and a proper excision map.
The result applies to non-smooth schemes. It gives exact sequences on
weight steps, graded weight pieces, and Hodge steps by strictness.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS

open Betti Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {Z U X : SchFT K}
    [Nonempty (Compactification X)] [Nonempty (Compactification Z)]
    [Nonempty (Compactification U)]

namespace Compactification.Localization

variable (A : Compactification X) (z : Z ⟶ X) [IsClosedImmersion z.hom]

/-- Cut the original boundary away from the enlarged boundary. -/
def excisionIso (i : ℤ) : relativeObj s (inner A z) i ≅ (closedModel A z).supported s i :=
  relativeProperIso s i (closedModel A z).inclusion (inner A z)
    (side A z) (extension A z).boundaryMap (Geometry.ClosedUnion.excision _ _)
    (preimage_side A z) (square A z)

omit [Nonempty (Compactification X)] [Nonempty (Compactification Z)] in
theorem second_excision (i : ℤ) :
    Triple.second s (inner A z) (outer A z) A.inclusion (triangle A z) i ≫
      (excisionIso s A z i).hom = (extension A z).pull s i := by
  have e := (relativeFunctor s i).map_comp (secondMap A z).op (excisionMap A z).op
  rw [show (secondMap A z).op ≫ (excisionMap A z).op =
    (excisionMap A z ≫ secondMap A z).op from rfl, excision_second] at e
  exact e.symm

/-- Identification of H_cⁱ(Z) with the third term of the triple. -/
def closedIso (i : ℤ) : compactSupport s i Z ≅ relativeObj s (inner A z) i :=
  compactSupportIso s i Z (closedModel A z) ≪≫ (excisionIso s A z i).symm

theorem properPull_closedIso (i : ℤ) :
    properPull s i z ≫ (closedIso s A z i).hom = (compactSupportIso s i X A).hom ≫
      Triple.second s (inner A z) (outer A z) A.inclusion (triangle A z) i := by
  apply (cancel_mono (excisionIso s A z i).hom).mp
  unfold closedIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, properPull_model, ← second_excision]
  exact (Category.assoc _ _ _).symm

variable (u : U ⟶ X) [IsOpenImmersion u.hom] (h : Set.range z.hom = (Set.range u.hom)ᶜ)

/-- Identification of H_cⁱ(U) with the first term of the triple. -/
def openIso (i : ℤ) : compactSupport s i U ≅ relativeObj s (outer A z) i :=
  (openModel A z u h).supportIso s i

omit [Nonempty (Compactification Z)] in
theorem openPush_openIso (i : ℤ) :
    openPush s i u ≫ (compactSupportIso s i X A).hom = (openIso s A z u h i).hom ≫
      Triple.first s (inner A z) (outer A z) A.inclusion (triangle A z) i := by
  have e := openPush_model s i u (represents_first A z u h)
  rw [ProperPair.supportIso_pair] at e
  exact e

/-- The connecting map computed using a chosen compactification of X. -/
def connecting ⦃i j : ℤ⦄ (e : i + 1 = j) : compactSupport s i Z ⟶ compactSupport s j U :=
  (closedIso s A z i).hom ≫ Triple.connecting s (inner A z) (outer A z) e ≫
    (openIso s A z u h j).inv

omit [Nonempty (Compactification X)] in
theorem connecting_openIso {i j : ℤ} (e : i + 1 = j) :
    connecting s A z u h e ≫ (openIso s A z u h j).hom =
      (closedIso s A z i).hom ≫ Triple.connecting s (inner A z) (outer A z) e := by
  unfold connecting
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem longExact :
    MHSCat.LongExact (fun i => openPush s i u) (fun i => properPull s i z)
      (connecting s A z u h) :=
  MHSCat.LongExact.of_iso _ _ _
    (Triple.first s (inner A z) (outer A z) A.inclusion (triangle A z))
    (Triple.second s (inner A z) (outer A z) A.inclusion (triangle A z))
    (Triple.connecting s (inner A z) (outer A z))
    (openIso s A z u h) (fun i => compactSupportIso s i X A)
    (closedIso s A z) (openPush_openIso s A z u h)
    (properPull_closedIso s A z) (fun _ => connecting_openIso s A z u h _)
    (Triple.longExact s (inner A z) (outer A z) A.inclusion (triangle A z))

end Compactification.Localization

namespace Betti

variable (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)

def localizationDelta ⦃i j : ℤ⦄ (e : i + 1 = j) :
    compactSupport s i Z ⟶ compactSupport s j U :=
  Localization.connecting s (Classical.arbitrary (Compactification X)) z u h e

/-- Localization, with the canonical maps on compactly supported groups. -/
theorem localization :
    MHSCat.LongExact (fun i => openPush s i u)
      (fun i => properPull s i z) (localizationDelta s u z h) :=
  Localization.longExact s (Classical.arbitrary (Compactification X)) z u h

end Betti
end StackMHS
