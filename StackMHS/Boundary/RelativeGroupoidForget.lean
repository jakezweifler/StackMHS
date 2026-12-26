module

public import StackMHS.Boundary.RelativeGroupoidLocalization
public import StackMHS.Hodge.SimplicialPairComparison

/-!
# Forget supports through the compactifying groupoid

We compare projection and the connecting homomorphism of relative action
nerves with the singular sequence of the underlying pair. Consequently
the map forgetting supports is the actual projection to an ambient
groupoid followed by ordinary pullback to its equivariant open part.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.GroupoidBetti

namespace StackMHS

private theorem descentSquare {A B C D E F : MHSCat.{0}}
    (u : A ⟶ B) (v : D ⟶ E) (x : B ≅ C) (y : E ≅ F)
    (r : A ⟶ D) (p : B ⟶ E) (q : C ⟶ F) (a : A ⟶ C) (b : D ⟶ F)
    (hu : u ≫ x.hom = a) (hv : v ≫ y.hom = b)
    (hr : a ≫ q = r ≫ b) (hp : x.hom ≫ q = p ≫ y.hom) :
    r ≫ v = u ≫ p := by
  apply (cancel_mono y.hom).mp
  rw [Category.assoc, hv, ← hr, ← hu, Category.assoc, hp, Category.assoc]

namespace ActionNerve

variable {K G : Type} [Field K] [Group G] [Finite G] (s : K →+* ℂ) (i : ℤ)
    {D X : SchFT K} (b : G →* End D) (a : G →* End X) (u : D ⟶ X)
    (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom)

abbrev ordinaryRestriction :
    (simplicialFunctor s i).obj (op (nerve a)) ⟶ (schemeCohomology s i).obj (op X) :=
  MHSCat.ofHom (pull s i a)

theorem ordinaryRestriction_total :
    ordinaryRestriction s i a ≫ (totalIso s i G X).hom =
      (simplicialFunctor s i).map (quotient a).op :=
  MHSCat.hom_ext (LinearMap.ext (pull_total s i a))

/-- Pullback from a normalized action nerve pair to the pair of schemes. -/
def relativeRestriction :
    (SimplicialPair.cohomology s i).obj (op (relativeOrbit b a u h).base) ⟶
      (relativeFunctor s i).obj (op (Arrow.mk u)) :=
  (SimplicialPair.cohomology s i).map (relativeOrbit b a u h).p.op ≫
    (relativeTotalIso s i G u).inv

theorem relativeRestriction_total :
    relativeRestriction s i b a u h ≫ (relativeTotalIso s i G u).hom =
      (SimplicialPair.cohomology s i).map (relativeOrbit b a u h).p.op := by
  exact (Category.assoc _ _ _).trans ((congrArg
    ((SimplicialPair.cohomology s i).map (relativeOrbit b a u h).p.op ≫ ·)
    (relativeTotalIso s i G u).inv_hom_id).trans (Category.comp_id _))

/-- Relative restriction is compatible with projection to the ambient scheme. -/
@[reassoc] theorem projection_restriction :
    (SimplicialPair.projection s i).app (op (relativeOrbit b a u h).base) ≫
        ordinaryRestriction s i a =
      relativeRestriction s i b a u h ≫ MHSCat.ofHom (relativeProjection s i u) :=
  descentSquare _ _ (relativeTotalIso s i G u) (totalIso s i G X)
    _ _ ((SimplicialPair.projection s i).app (op (relativeOrbit b a u h).total))
    _ _ (relativeRestriction_total s i b a u h) (ordinaryRestriction_total s i a)
    ((SimplicialPair.projection s i).naturality (relativeOrbit b a u h).p.op)
    (SimplicialPair.comparison_projection s i (Arrow.mk (augmentedMap (MonoidHom.id G) u)))

/-- The connecting homomorphisms also agree, including the change in cutoff. -/
@[reassoc] theorem connecting_restriction {j : ℤ} (e : i + 1 = j) :
    (SimplicialPair.connecting s i e).app (op (relativeOrbit b a u h).base) ≫
        relativeRestriction s j b a u h =
      ordinaryRestriction s i b ≫ MHSCat.ofHom (relativeDelta s i u e) :=
  descentSquare _ _ (totalIso s i G D) (relativeTotalIso s j G u)
    _ _ ((SimplicialPair.connecting s i e).app (op (relativeOrbit b a u h).total))
    _ _ (ordinaryRestriction_total s i b) (relativeRestriction_total s j b a u h)
    ((SimplicialPair.connecting s i e).naturality (relativeOrbit b a u h).p.op)
    (SimplicialPair.comparison_connecting s i (Arrow.mk (augmentedMap (MonoidHom.id G) u)) e)

end ActionNerve

private theorem restrictSquare {A B C D E F : MHSCat.{0}}
    (a : A ⟶ B) (b : D ⟶ E) (r : A ⟶ D) (u : B ⟶ E)
    (v : B ⟶ C) (w : E ⟶ F) (p : C ⟶ F)
    (h : a ≫ u = r ≫ b) (k : u ≫ w = v ≫ p) :
    r ≫ b ≫ w = (a ≫ v) ≫ p := by
  rw [← Category.assoc, ← h, Category.assoc, k, Category.assoc]

namespace FiniteAction

variable {K G H : Type} [Field K] [Group G] [Finite G] [Group H] [Finite H]
    (s : K →+* ℂ) (i : ℤ) {D X Y : SchFT K}
    (b : G →* End D) (a : G →* End X) (u : D ⟶ X)
    (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom)

def restriction : cohomology s i (groupoid a) ⟶ MHSCat.of (singularMHS s i X) :=
  (invariantsIso s i a).hom ≫ MHSCat.ofHom (singularAction_isSub s i a).inclusion

instance restriction_mono : Mono (restriction s i a) := by
  have hi : Mono (MHSCat.ofHom (singularAction_isSub s i a).inclusion) :=
    (MHSCat.mono_iff_injective _).mpr (singularAction s i a).invariants.subtype_injective
  unfold restriction
  infer_instance

@[reassoc] theorem restriction_naturality (c : H →* End Y) (φ : G →* H) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (c (φ g)).asHom) :
    pull s i (hom a c φ f e) ≫ restriction s i a =
      restriction s i c ≫ MHSCat.ofHom (singularPull s i f) :=
  MHSCat.hom_ext (LinearMap.ext (invariantsIso_pull s i a c φ f e))

def pairRestriction :
    Presentation.Pair.cohomology s i (actionPair b a u h) ⟶ MHSCat.of (relativeMHS s i u) :=
  (SimplicialPair.cohomology s i).map (pairNerveIso b a u h).hom.op ≫
    ActionNerve.relativeRestriction s i b a u h

@[reassoc] theorem projection_restriction :
    Presentation.Pair.projection s i (actionPair b a u h) ≫ restriction s i a =
      pairRestriction s i b a u h ≫ MHSCat.ofHom (relativeProjection s i u) :=
  restrictSquare ((SimplicialPair.cohomology s i).map (pairNerveIso b a u h).hom.op)
    ((cohomologyIso s i a).hom) _ _
    (ActionNerve.relativeRestriction s i b a u h) (ActionNerve.ordinaryRestriction s i a) _
    ((SimplicialPair.projection s i).naturality (pairNerveIso b a u h).hom.op)
    (ActionNerve.projection_restriction s i b a u h)

@[reassoc] theorem connecting_restriction {j : ℤ} (e : i + 1 = j) :
    Presentation.Pair.connecting s i (actionPair b a u h) e ≫ pairRestriction s j b a u h =
      restriction s i b ≫ MHSCat.ofHom (relativeDelta s i u e) :=
  restrictSquare ((cohomologyIso s i b).hom)
    ((SimplicialPair.cohomology s j).map (pairNerveIso b a u h).hom.op) _ _
    (ActionNerve.ordinaryRestriction s i b) (ActionNerve.relativeRestriction s j b a u h) _
    ((SimplicialPair.connecting s i e).naturality (pairNerveIso b a u h).hom.op)
    (ActionNerve.connecting_restriction s i b a u h e)

variable [Nonempty (Compactification X)] {A : Compactification X} (r : A.Action a)

/-- Restrict compact supports to the underlying scheme. -/
def supportRestriction : compactlySupported s i a ⟶ compactSupport s i X :=
  (invariantSupportIso s i a).hom ≫ MHSCat.ofHom (compactAction_isSub s i a).inclusion

instance supportRestriction_mono : Mono (supportRestriction s i a) := by
  have hi : Mono (MHSCat.ofHom (compactAction_isSub s i a).inclusion) :=
    (MHSCat.mono_iff_injective _).mpr (compactAction s i a).invariants.subtype_injective
  unfold supportRestriction
  infer_instance

@[reassoc] theorem forgetCompact_restriction :
    forgetCompact s i a ≫ restriction s i a =
      supportRestriction s i a ≫ forgetSupport s i X := by
  rw [restriction, ← Category.assoc, forgetCompact_invariants, Category.assoc]
  rfl

private theorem restriction_model_aux {A B C D E F G : MHSCat.{0}}
    (x : A ≅ B) (y : C ≅ D) (z : D ≅ B) (t : B ⟶ E) (h : E ≅ F) (q : F ≅ G) (p : D ⟶ G)
    (w : z.hom ≫ t ≫ (h.hom ≫ q.hom) = p) :
    (x.hom ≫ (z.inv ≫ y.inv)) ≫ (y.hom ≫ (p ≫ q.inv)) =
      (x.hom ≫ t) ≫ h.hom := by
  rw [← w]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem restriction_model :
    (compactificationIso s i a r).hom ≫
        pairRestriction s i r.boundary r.ambient A.inclusion r.boundary_comm =
      supportRestriction s i a ≫ (compactSupportIso s i X A).hom :=
  restriction_model_aux (invariantSupportIso s i a) (r.groupoidSupportIso s i)
    (r.nerveSupportIso s i) (MHSCat.ofHom (compactAction_isSub s i a).inclusion)
    (compactSupportIso s i X A) (ActionNerve.relativeTotalIso s i G A.inclusion) _
    (r.nerveSupportIso_hom s i)

private theorem projection_aux {A B C D E F : MHSCat.{0}}
    (x : A ≅ B) (p : B ⟶ C) (r : C ⟶ F) (t : B ⟶ E) (f : E ⟶ F)
    (a : A ⟶ D) (h : D ≅ E)
    (w : p ≫ r = t ≫ f) (m : x.hom ≫ t = a ≫ h.hom) :
    (x.hom ≫ p) ≫ r = a ≫ h.hom ≫ f := by
  rw [Category.assoc, w, ← Category.assoc, m, Category.assoc]

private theorem connecting_aux {A B C D E F : MHSCat.{0}}
    (x : A ≅ B) (p : C ⟶ B) (r : C ⟶ F) (t : B ⟶ E) (f : F ⟶ E)
    (a : A ⟶ D) (h : D ≅ E)
    (w : p ≫ t = r ≫ f) (m : x.hom ≫ t = a ≫ h.hom) :
    (p ≫ x.inv) ≫ a = r ≫ f ≫ h.inv := by
  apply (cancel_mono h.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← m, Iso.inv_hom_id_assoc, w]

@[reassoc] theorem toAmbient_restriction :
    toAmbient s i a r ≫ restriction s i r.ambient =
      supportRestriction s i a ≫ (compactSupportIso s i X A).hom ≫
        MHSCat.ofHom (relativeProjection s i A.inclusion) :=
  projection_aux (compactificationIso s i a r) (Presentation.Pair.projection s i r.presentationPair)
    (restriction s i r.ambient) _ _ (supportRestriction s i a) (compactSupportIso s i X A)
    (projection_restriction s i r.boundary r.ambient A.inclusion r.boundary_comm)
    (restriction_model s i a r)

@[reassoc] theorem fromBoundary_restriction {j : ℤ} (e : i + 1 = j) :
    fromBoundary s a r e ≫ supportRestriction s j a =
      restriction s i r.boundary ≫ MHSCat.ofHom (relativeDelta s i A.inclusion e) ≫
        (compactSupportIso s j X A).inv :=
  connecting_aux (compactificationIso s j a r)
    (Presentation.Pair.connecting s i r.presentationPair e) (restriction s i r.boundary) _ _
    (supportRestriction s j a) (compactSupportIso s j X A)
    (connecting_restriction s i r.boundary r.ambient A.inclusion r.boundary_comm e)
    (restriction_model s j a r)

/-- The intrinsic formula on the chosen groupoid pair is independent of
the equivariant compactification and agrees with forgetting supports. -/
theorem forgetCompact_eq :
    toAmbient s i a r ≫ pull s i
        (hom a r.ambient (MonoidHom.id G) A.j (fun g => (r.comm g).symm)) =
      forgetCompact s i a := by
  apply (cancel_mono (restriction s i a)).mp
  rw [Category.assoc, restriction_naturality, ← Category.assoc, toAmbient_restriction,
    forgetCompact_restriction, Category.assoc, ← forgetSupport_model s i A]
  exact congrArg (supportRestriction s i a ≫ ·)
    (Category.assoc (compactSupportIso s i X A).hom
      (MHSCat.ofHom (relativeProjection s i A.inclusion)) (MHSCat.ofHom (singularPull s i A.j)))

end FiniteAction

end StackMHS
