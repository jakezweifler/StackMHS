module

public import StackMHS.Hodge.QuotientSupports
public import StackMHS.Weights.SupportedInterior

/-!
# Interior cohomology and the invariant part

For an equivariant map of rational representations of a finite group,
averaging identifies the image on invariants with the invariant part of
the image. Apply this to the map forgetting supports. The resulting
identification is an isomorphism of MHS, with no smoothness assumption.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS

namespace MHS.Hom

variable {G U V : Type*} [Group G] [Finite G]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {M : MHS U} {N : MHS V}

/-- If an image class is invariant, average any preimage to obtain an invariant preimage. -/
theorem map_invariants_eq (f : Hom M N) (ρ : Representation ℚ G U) (σ : Representation ℚ G V)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    ρ.invariants.map f.toLinearMap = σ.invariants ⊓ LinearMap.range f.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun g => (hf g x).symm.trans (congrArg f (hx g)), x, rfl⟩
  · rintro _ ⟨hx, x, rfl⟩
    exact ⟨rationalAverage ρ x, rationalAverage_mem _ _,
      (f.map_rationalAverage ρ σ hf x).trans (rationalAverage_fixed σ _ hx)⟩

end MHS.Hom

namespace MHSCat

/-- Identify a monomorphism with any substructure that equals its actual range. -/
def subIso {X Y : MHSCat.{0}} (f : X ⟶ Y) [Mono f] {P : Submodule ℚ Y}
    (hP : Y.str.IsSub P) (e : LinearMap.range (hom f).toLinearMap = P) :
    X ≅ of hP.sub := by
  let u : X ⟶ of hP.sub := ofHom ((hom f).liftSub hP e.le)
  have : IsIso u := by
    apply isIso_of_bijective
    refine ⟨fun x y h => (mono_iff_injective f).mp inferInstance (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := e.ge y.property
    exact ⟨x, Subtype.ext hx⟩
  exact asIso u

end MHSCat

namespace FiniteAction

variable {B : BigFppfSite.{0}} {K G : Type} [Field K] [Group G] [Finite G]
    (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {X : SchFT K} (hX : B.Contains X.X) (a : G →* End X)
    [Nonempty (Compactification X)]

/-- Invariant classes that come from compact supports on X. -/
abbrev fixedInterior :=
  (singularAction s i a).invariants ⊓ LinearMap.range (MHSCat.hom (forgetSupport s i X)).toLinearMap

theorem supportRestriction_range :
    LinearMap.range (MHSCat.hom (supportRestriction s i a)).toLinearMap =
      (compactAction s i a).invariants := by
  have e := (MHSCat.isIso_iff_bijective (invariantSupportIso s i a).hom).mp (by infer_instance)
  change LinearMap.range ((compactAction s i a).invariants.subtype.comp
    (MHSCat.hom (invariantSupportIso s i a).hom).toLinearMap) = _
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top,
    Submodule.range_subtype]

theorem fixedInterior_eq :
    LinearMap.range (MHSCat.hom (supportRestriction s i a ≫ forgetSupport s i X)).toLinearMap =
      fixedInterior s i a := by
  change LinearMap.range ((MHSCat.hom (forgetSupport s i X)).toLinearMap.comp
    (MHSCat.hom (supportRestriction s i a)).toLinearMap) = _
  rw [LinearMap.range_comp, supportRestriction_range]
  exact MHS.Hom.map_invariants_eq _ _ _ (forgetSupport_action s i a)

/-- The invariant part of the scheme's interior cohomology is a sub-MHS. -/
theorem fixedInterior_sub : (singularMHS s i X).IsSub (fixedInterior s i a) := by
  rw [← fixedInterior_eq]
  exact (MHSCat.hom (supportRestriction s i a ≫ forgetSupport s i X)).isSub_range

def interiorRestriction :
    MHSCat.of (stackInterior.{w} s i hS hX a) ⟶ MHSCat.of (singularMHS s i X) :=
  MHSCat.ofHom (MHSCat.hom (stackForget.{w} s i hS hX a)).isSub_range.inclusion ≫
    stackRestriction.{w} s i hS hX a

instance interiorRestriction_mono : Mono (interiorRestriction.{w} s i hS hX a) := by
  have : Mono (MHSCat.ofHom (MHSCat.hom (stackForget.{w} s i hS hX a)).isSub_range.inclusion) :=
    (MHSCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  unfold interiorRestriction
  infer_instance

theorem interiorRestriction_range :
    LinearMap.range (MHSCat.hom (interiorRestriction.{w} s i hS hX a)).toLinearMap =
      fixedInterior s i a := by
  rw [← fixedInterior_eq, ← stackForget_restriction.{w} s i hS hX a]
  let f := (MHSCat.hom (stackForget.{w} s i hS hX a)).toLinearMap
  let g := (MHSCat.hom (stackRestriction.{w} s i hS hX a)).toLinearMap
  change LinearMap.range (g.comp (LinearMap.range f).subtype) = LinearMap.range (g.comp f)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.range_comp]

/-- Restriction identifies interior cohomology with invariant interior classes. -/
def stackInteriorIso :
    MHSCat.of (stackInterior.{w} s i hS hX a) ≅ MHSCat.of (fixedInterior_sub s i a).sub :=
  MHSCat.subIso (interiorRestriction.{w} s i hS hX a) (fixedInterior_sub s i a)
    (interiorRestriction_range.{w} s i hS hX a)

end FiniteAction

end StackMHS
