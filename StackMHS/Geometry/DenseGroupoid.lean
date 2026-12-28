module

public import StackMHS.Descent.GroupoidNerve
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantSubscheme.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.NowhereDenseImage

/-!
# A dense invariant open with finite étale source

For a quasi-compact étale source, Tag 03I1 gives an open of finiteness.
Its complement is closed nowhere dense. The source is open and the target
quasi-finite, so the saturation of the complement is nowhere dense by
Tags 03HR and 03J2. The saturation is invariant by Tag 03LO, and
invariance survives closure since both maps are open.
-/

public section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids

universe u

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} (G : GroupoidScheme S)

private theorem saturation_invariant (Z : Set G.objects.left) :
    let A := G.target.left.base '' (G.source.left.base ⁻¹' Z)
    G.source.left.base ⁻¹' A = G.target.left.base ⁻¹' A := by
  intro A
  have hA : IsInvariantSet G A :=
    AlgebraicGeometry.GroupoidScheme.isInvariantSet_target_image_source_preimage G Z
  have hs : G.inverse.left ≫ G.source.left = G.target.left :=
    congrArg Over.Hom.left G.source_inverse
  have ht : G.inverse.left ≫ G.target.left = G.source.left :=
    congrArg Over.Hom.left G.target_inverse
  refine Set.Subset.antisymm (fun r hr => hA r hr) fun r hr => ?_
  change G.source.left.base r ∈ A
  rw [← ht, Scheme.Hom.comp_apply]
  apply hA
  rw [← Scheme.Hom.comp_apply, hs]
  exact hr

/-- Any dense open of the objects of a quasi-compact étale groupoid
contains a dense open stable under all arrows. -/
theorem exists_dense_invariant_le [Etale G.source.left] [QuasiCompact G.source.left]
    (U : G.objects.left.Opens) (hd : Dense (U : Set G.objects.left)) :
    ∃ V : G.objects.left.Opens, Dense (V : Set G.objects.left) ∧
      G.source.left ⁻¹ᵁ V = G.target.left ⁻¹ᵁ V ∧ V ≤ U := by
  have := groupoidInverse_left_isIso G
  have h : G.target.left = G.inverse.left ≫ G.source.left :=
    congrArg Over.Hom.left G.source_inverse.symm
  have : Etale G.target.left := by rw [h]; infer_instance
  have : QuasiCompact G.target.left := by rw [h]; infer_instance
  have : LocallyQuasiFinite G.target.left := (locallyQuasiFinite_of_etale _).2
  let Z := (U : Set G.objects.left)ᶜ
  let A := G.target.left.base '' (G.source.left.base ⁻¹' Z)
  have hZ := isClosed_compl_and_isNowhereDense_compl.mpr ⟨U.is_open', hd⟩
  have hP := isClosedNowhereDense_preimage_of_isOpenMap G.source.left.base
    G.source.left.continuous G.source.left.isOpenMap Z hZ.1 hZ.2
  have hA : IsNowhereDense A :=
    isNowhereDense_image_of_quasiFinite G.target.left _ hP.1 hP.2
  let V : G.objects.left.Opens := ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨V, interior_eq_empty_iff_dense_compl.mp hA, ?_, ?_⟩
  · apply TopologicalSpace.Opens.ext
    change G.source.left.base ⁻¹' (closure A)ᶜ = G.target.left.base ⁻¹' (closure A)ᶜ
    rw [Set.preimage_compl, Set.preimage_compl,
      G.source.left.isOpenMap.preimage_closure_eq_closure_preimage G.source.left.continuous,
      G.target.left.isOpenMap.preimage_closure_eq_closure_preimage G.target.left.continuous,
      saturation_invariant G Z]
  · intro x hx
    by_contra hxU
    apply hx
    refine subset_closure ⟨G.identity.left.base x, ?_, ?_⟩
    · change G.source.left.base (G.identity.left.base x) ∈ Z
      rw [← Scheme.Hom.comp_apply, identity_left_comp_source_left]
      exact hxU
    · rw [← Scheme.Hom.comp_apply, identity_left_comp_target_left]
      rfl

/-- On a dense invariant open the source of an étale SFT groupoid is finite. -/
theorem exists_dense_invariant_finite [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] :
    ∃ V : (objects G).X.Opens, Dense (V : Set (objects G).X) ∧
      (source G).hom ⁻¹ᵁ V = (target G).hom ⁻¹ᵁ V ∧ IsFinite ((source G).hom ∣_ V) := by
  have : Etale G.source.left := ‹Etale (source G).hom›
  have := isSFT_left G.source
  have : LocallyQuasiFinite G.source.left := (locallyQuasiFinite_of_etale _).2
  obtain ⟨U, hd, hf⟩ := exists_dense_open_isFinite_of_quasiFinite G.source.left
  obtain ⟨V, hdV, hi, hVU⟩ := exists_dense_invariant_le G U hd
  refine ⟨V, hdV, hi, ?_⟩
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hVU]
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    Stacks.Morphisms.isFinite_isZariskiLocalAtTarget.toRespects
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
    (morphismRestrictRestrict G.source.left U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq _ e)).mp
      (by infer_instance)

end StackMHS.Descent.Groupoid
