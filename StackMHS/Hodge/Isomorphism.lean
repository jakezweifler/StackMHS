module

public import StackMHS.Hodge.Factor
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isomorphisms detected on the rational vector space

Strictness makes the inverse of any bijective MHS map filtered. Applied to
the first isomorphism theorem, the canonical coimage-to-image map and its
inverse are both MHS morphisms. See Deligne, *Théorie de Hodge II*, 2.3.5.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS.Hom

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V} (f : Hom M N)

/-- The inverse rational map preserves W and F by strictness of the forward map. -/
def inverse (hf : Function.Bijective f.toLinearMap) : Hom N M := by
  let g := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
  have hgf : g.comp f.toLinearMap = LinearMap.id :=
    LinearMap.ext (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply
  refine ⟨g, fun n => ?_, fun p => ?_⟩
  · have h := f.strictW n
    rw [LinearMap.range_eq_top.mpr hf.surjective, top_inf_eq] at h
    rw [← h, ← Submodule.map_comp, hgf, Submodule.map_id]
  · have h := f.strictF p
    have hs : Function.Surjective (f.toLinearMap.baseChange ℂ) :=
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective ℚ ℂ
        f.toLinearMap).mpr hf.surjective
    rw [LinearMap.range_eq_top.mpr hs, top_inf_eq] at h
    rw [← h, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hgf,
      LinearMap.baseChange_id, Submodule.map_id]

@[simp] theorem inverse_comp (hf : Function.Bijective f.toLinearMap) :
    (f.inverse hf).comp f = id M :=
  Hom.ext (LinearMap.ext (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply)

@[simp] theorem comp_inverse (hf : Function.Bijective f.toLinearMap) :
    f.comp (f.inverse hf) = id N :=
  Hom.ext (LinearMap.ext (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply)

/-- The quotient of the source by its kernel. -/
abbrev coimage := f.isSub_ker.quotient

/-- The canonical factorization through the coimage and image. -/
def coimageToImage : Hom f.coimage f.image :=
  (f.liftSub f.isSub_range le_rfl).descQuotient f.isSub_ker (by
    intro x hx
    exact Subtype.ext (show f.toLinearMap x = 0 from hx))

theorem coimageToImage_eq :
    f.coimageToImage.toLinearMap = f.toLinearMap.quotKerEquivRange.toLinearMap := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (LinearMap.ker f.toLinearMap).mkQ_surjective y
  rfl

theorem coimageToImage_bijective : Function.Bijective f.coimageToImage.toLinearMap := by
  rw [f.coimageToImage_eq]
  exact f.toLinearMap.quotKerEquivRange.bijective

/-- Inverse in MHS to the canonical coimage-to-image map. -/
def imageToCoimage : Hom f.image f.coimage :=
  f.coimageToImage.inverse f.coimageToImage_bijective

@[simp] theorem imageToCoimage_comp : f.imageToCoimage.comp f.coimageToImage = id f.coimage :=
  f.coimageToImage.inverse_comp _

@[simp] theorem coimageToImage_comp : f.coimageToImage.comp f.imageToCoimage = id f.image :=
  f.coimageToImage.comp_inverse _

theorem factorization :
    f.isSub_range.inclusion.comp (f.coimageToImage.comp f.isSub_ker.projection) = f := by
  apply Hom.ext
  rfl

end StackMHS.MHS.Hom
