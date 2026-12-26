module

public import StackMHS.Hodge.Biproduct
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The abelian category of rational mixed Hodge structures

Deligne, *Théorie de Hodge II*, 2.3.5. The kernel and cokernel filtrations
are the concrete subspace and quotient filtrations. Forgetting both filtrations
preserves those constructions. Consequently the coimage-to-image comparison
is an isomorphism after forgetting, hence also before forgetting by strictness.

This is the comparison argument used for `FGModuleCat` in mathlib, here
using reflection of isomorphisms for a functor which is only faithful.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.MHSCat

variable {X Y Z : MHSCat.{u}}

/-- The underlying linear maps detect a zero composite. -/
theorem comp_eq_zero_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = 0 ↔ (hom g).toLinearMap.comp (hom f).toLinearMap = 0 :=
  ⟨fun h => congrArg (fun k => (hom k).toLinearMap) h, fun h => hom_ext h⟩

variable (f : X ⟶ Y)

/-- Inclusion of the rational kernel, endowed with the induced filtrations. -/
def kernelCone : KernelFork f :=
  KernelFork.ofι (ofHom (hom f).isSub_ker.inclusion)
    (hom_ext (LinearMap.comp_ker_subtype (hom f).toLinearMap))

/-- The universal kernel property for Hodge morphisms. -/
def kernelIsLimit : IsLimit (kernelCone f) :=
  Fork.IsLimit.ofExistsUnique fun s =>
    (hom s.ι).kernel_existsUnique (hom f) ((comp_eq_zero_iff s.ι f).mp (KernelFork.condition s))

/-- Projection to the rational quotient by the image, with its quotient filtrations. -/
def cokernelCocone : CokernelCofork f :=
  CokernelCofork.ofπ (ofHom (hom f).isSub_range.projection)
    (hom_ext (LinearMap.range_mkQ_comp (hom f).toLinearMap))

/-- The universal cokernel property for Hodge morphisms. -/
def cokernelIsColimit : IsColimit (cokernelCocone f) :=
  Cofork.IsColimit.ofExistsUnique fun s =>
    (hom f).cokernel_existsUnique (hom s.π) ((comp_eq_zero_iff f s.π).mp (CokernelCofork.condition s))

instance : HasKernels MHSCat.{u} :=
  ⟨fun f => HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

instance : HasCokernels MHSCat.{u} :=
  ⟨fun f => HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩

instance forget_preservesKernel : PreservesLimit (parallelPair f 0) forget :=
  preservesLimit_of_preserves_limit_cone (kernelIsLimit f) <|
    ((kernelCone f).isLimitMapConeEquiv forget).symm (ModuleCat.kernelIsLimit (forget.map f))

instance forget_preservesCokernel : PreservesColimit (parallelPair f 0) forget :=
  preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f) <|
    ((cokernelCocone f).isColimitMapCoconeEquiv forget).symm
      (ModuleCat.cokernelIsColimit (forget.map f))

/-- The categorical comparison of the coimage with the image is invertible. -/
theorem coimageImageComparison_isIso : IsIso (Abelian.coimageImageComparison f) := by
  have := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison forget f).symm
  exact isIso_of_reflects_iso _ forget

/-- The category of finite-dimensional rational mixed Hodge structures is abelian. -/
instance abelian : Abelian MHSCat.{u} :=
  letI := @coimageImageComparison_isIso.{u}
  Abelian.ofCoimageImageComparisonIsIso

instance forget_preservesFiniteLimits : PreservesFiniteLimits forget.{u} :=
  Functor.preservesFiniteLimits_of_preservesKernels forget

instance forget_preservesFiniteColimits : PreservesFiniteColimits forget.{u} :=
  Functor.preservesFiniteColimits_of_preservesCokernels forget

/-- A Hodge morphism is mono exactly when its rational linear map is injective. -/
theorem mono_iff_injective : Mono f ↔ Function.Injective (hom f).toLinearMap :=
  (forget.mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective (forget.map f))

/-- A Hodge morphism is epi exactly when its rational linear map is surjective. -/
theorem epi_iff_surjective : Epi f ↔ Function.Surjective (hom f).toLinearMap :=
  (forget.epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective (forget.map f))

/-- Isomorphisms are detected on the rational vector spaces. -/
theorem isIso_iff_bijective : IsIso f ↔ Function.Bijective (hom f).toLinearMap :=
  ⟨fun _ => (asIso (forget.map f)).toLinearEquiv.bijective, isIso_of_bijective f⟩

variable (S : ShortComplex MHSCat.{u})

/-- Exactness is equivalent to exactness at the underlying rational vector space. -/
theorem exact_iff :
    S.Exact ↔ Function.Exact (hom S.f).toLinearMap (hom S.g).toLinearMap :=
  (S.exact_map_iff_of_faithful forget).symm.trans
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map forget))

/-- Short exactness requires precisely the three conditions on rational linear maps. -/
theorem shortExact_iff :
    S.ShortExact ↔ Function.Injective (hom S.f).toLinearMap ∧
      Function.Exact (hom S.f).toLinearMap (hom S.g).toLinearMap ∧
      Function.Surjective (hom S.g).toLinearMap where
  mp h := ⟨(mono_iff_injective S.f).mp h.mono_f, (exact_iff S).mp h.exact,
    (epi_iff_surjective S.g).mp h.epi_g⟩
  mpr h :=
    { exact := (exact_iff S).mpr h.2.1
      mono_f := (mono_iff_injective S.f).mpr h.1
      epi_g := (epi_iff_surjective S.g).mpr h.2.2 }

/-- The canonical sequence of a rational substructure and its quotient. -/
def substructureComplex {X : MHSCat.{u}} {A : Submodule ℚ X} (h : X.str.IsSub A) :
    ShortComplex MHSCat.{u} :=
  ShortComplex.mk (ofHom h.inclusion) (ofHom h.projection) <|
    (comp_eq_zero_iff ..).mpr (LinearMap.exact_subtype_mkQ A).linearMap_comp_eq_zero

theorem substructure_shortExact {X : MHSCat.{u}} {A : Submodule ℚ X} (h : X.str.IsSub A) :
    (substructureComplex h).ShortExact :=
  (shortExact_iff _).mpr ⟨A.subtype_injective, LinearMap.exact_subtype_mkQ A, A.mkQ_surjective⟩

end StackMHS.MHSCat
