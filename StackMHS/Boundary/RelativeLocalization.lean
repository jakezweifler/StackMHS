module

public import StackMHS.Boundary.RelativeNaturality
public import StackMHS.Hodge.FixedLocalization

/-!
# Localization and forgetting supports for finite action nerves

We transport the localization sequence of invariant compact supports to
the actual relative simplicial compactifications. The closed restriction
agrees with proper pullback by a map of pairs after refinement. Forgetting
supports is natural for proper maps and an isomorphism for proper schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti

namespace StackMHS.ActionNerve

variable {G H K : Type} [Group G] [Finite G] [Group H] [Finite H] [Field K]
    (s : K →+* ℂ) (i : ℤ) {U Z X V : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification Z)]
    [Nonempty (Compactification X)] [Nonempty (Compactification V)]
    (a : G →* End U) (b : G →* End Z) (c : G →* End X)
    (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)
    (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
    (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom)

/-- Extension by zero for an equivariant open immersion. -/
def supportOpen (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom) :
    compactlySupported s i a ⟶ compactlySupported s i c :=
  (compactlySupportedIso s i a).hom ≫ invariantOpenPush s i a c u eu ≫
    (compactlySupportedIso s i c).inv

@[reassoc] theorem supportOpen_invariants :
    supportOpen s i a c u eu ≫ (compactlySupportedIso s i c).hom =
      (compactlySupportedIso s i a).hom ≫ invariantOpenPush s i a c u eu := by
  rw [supportOpen, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The boundary map of the open-closed decomposition. -/
def supportDelta (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
    (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom) ⦃i j : ℤ⦄ (e : i + 1 = j) :
    compactlySupported s i b ⟶ compactlySupported s j a :=
  (compactlySupportedIso s i b).hom ≫ invariantDelta s a b c u z h eu ez e ≫
    (compactlySupportedIso s j a).inv

@[reassoc] theorem supportDelta_invariants {i j : ℤ} (e : i + 1 = j) :
    supportDelta s a b c u z h eu ez e ≫ (compactlySupportedIso s j a).hom =
      (compactlySupportedIso s i b).hom ≫ invariantDelta s a b c u z h eu ez e := by
  rw [supportDelta, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Exact on all weight and Hodge levels and on the weight graded pieces
by `MHSCat.LongExact.weight`, `.hodge` and `.grWeight`. -/
theorem supportLocalization :
    MHSCat.LongExact (fun i => supportOpen s i a c u eu)
      (fun i => supportPull s i b c (MonoidHom.id G) z ez)
      (supportDelta s a b c u z h eu ez) :=
  MHSCat.LongExact.of_iso _ _ _ _ _ _
    (fun i => compactlySupportedIso s i a) (fun i => compactlySupportedIso s i c)
    (fun i => compactlySupportedIso s i b)
    (fun i => supportOpen_invariants s i a c u eu)
    (fun i => supportPull_invariants s i b c (MonoidHom.id G) z ez)
    (fun e => supportDelta_invariants s a b c u z h eu ez e)
    (invariantLocalization s a b c u z h eu ez)

abbrev ordinaryIso :
    (simplicialFunctor s i).obj (op (nerve a)) ≅ MHSCat.of (singularInvariants s i a) :=
  quotientIso s i a

/-- Forget supports from relative compactification to ordinary simplicial cohomology. -/
def forgetCompact :
    compactlySupported s i a ⟶ (simplicialFunctor s i).obj (op (nerve a)) :=
  (compactlySupportedIso s i a).hom ≫ invariantForget s i a ≫ (ordinaryIso s i a).inv

@[reassoc] theorem forgetCompact_invariants :
    forgetCompact s i a ≫ (ordinaryIso s i a).hom =
      (compactlySupportedIso s i a).hom ≫ invariantForget s i a := by
  rw [forgetCompact, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For a proper action scheme, the compact-support model recovers the
ordinary mixed Hodge structure. -/
theorem forgetCompact_proper [IsProper U.π] : IsIso (forgetCompact s i a) := by
  have := invariantForget_proper s i a
  unfold forgetCompact
  infer_instance

def properIso [IsProper U.π] :
    compactlySupported s i a ≅ (simplicialFunctor s i).obj (op (nerve a)) :=
  letI := forgetCompact_proper s i a
  asIso (forgetCompact s i a)

variable (d : H →* End V) (φ : G →* H) (f : U ⟶ V) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (d (φ g)).asHom)

@[reassoc] theorem invariantForget_naturality :
    invariantProperPull s i a d φ f e ≫ invariantForget s i a =
      invariantForget s i d ≫ MHSCat.ofHom (invariantPull s i a d φ f e) := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (congrArg (fun t => MHSCat.hom t x.val) (forgetSupport_natural s i f))

@[reassoc] theorem forgetCompact_naturality :
    supportPull s i a d φ f e ≫ forgetCompact s i a =
      forgetCompact s i d ≫ (simplicialFunctor s i).map (map a d φ f e).op := by
  have h : (simplicialFunctor s i).map (map a d φ f e).op ≫ (ordinaryIso s i a).hom =
      (ordinaryIso s i d).hom ≫ MHSCat.ofHom (invariantPull s i a d φ f e) :=
    quotientIso_naturality s i a d φ f e
  apply (cancel_mono (ordinaryIso s i a).hom).mp
  rw [Category.assoc, forgetCompact_invariants, ← Category.assoc, supportPull_invariants,
    Category.assoc, invariantForget_naturality, Category.assoc (forgetCompact s i d),
    h, forgetCompact_invariants_assoc]

end StackMHS.ActionNerve
