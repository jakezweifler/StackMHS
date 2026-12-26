module

public import StackMHS.Hodge.Abelian
public import StackMHS.Hodge.Pure
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Exact weight, weight-graded and Hodge functors

Deligne, *Théorie de Hodge II*, 2.3.5. Each weight step and each weight
graded piece retains its own Hodge structure. A Hodge step takes values in
complex vector spaces. Strictness supplies short exactness on the concrete
maps, from which preservation of homology and finite (co)limits follows.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.MHSCat

section Weights

variable (n : ℤ)

/-- The weight substructure functor, on the actual subspaces. -/
def weight : MHSCat.{u} ⥤ MHSCat.{u} where
  obj X := of (X.str.isSub_W n).sub
  map f := ofHom ((hom f).weightHom n)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (weight.{u} n).Additive where
  map_add := rfl

instance : (weight.{u} n).Linear ℚ where
  map_smul _ _ := rfl

/-- The associated graded functor for weights, with the induced pure structures. -/
def grWeight : MHSCat.{u} ⥤ MHSCat.{u} where
  obj X := of (X.str.grWeight n)
  map f := ofHom ((hom f).grWeightHom n)
  map_id X := MHS.Hom.grWeightHom_id X.str n
  map_comp f g := MHS.Hom.grWeightHom_comp (hom g) (hom f) n

theorem grWeight_pure (X : MHSCat.{u}) : ((grWeight n).obj X).str.IsPure n :=
  X.str.isPure_grWeight n

instance : (grWeight.{u} n).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (Filtered.previous X.str.W n).mkQ_surjective x
    rfl

instance : (grWeight.{u} n).Linear ℚ where
  map_smul {X Y} f r := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (Filtered.previous X.str.W n).mkQ_surjective x
    rfl

/-- The weight filtration is a natural filtration of the identity. -/
def weightι : weight.{u} n ⟶ 𝟭 _ where
  app X := ofHom (X.str.isSub_W n).inclusion
  naturality _ _ _ := rfl

/-- Natural projection from the weight step to its graded piece. -/
def grWeightπ : weight.{u} n ⟶ grWeight n where
  app X := ofHom (X.str.isSub_previous n).projection
  naturality _ _ _ := rfl

instance (X : MHSCat.{u}) : Mono ((weightι n).app X) :=
  (mono_iff_injective _).mpr (X.str.W n).subtype_injective

instance (X : MHSCat.{u}) : Epi ((grWeightπ n).app X) :=
  (epi_iff_surjective _).mpr (Filtered.previous X.str.W n).mkQ_surjective

/-- Natural maps of the increasing weight filtration. -/
def weightInclusion {i j : ℤ} (h : i ≤ j) : weight.{u} i ⟶ weight j where
  app X := ofHom <| (X.str.isSub_W i).inclusion.liftSub (X.str.isSub_W j) (by
    rintro _ ⟨x, rfl⟩
    exact X.str.monoW h x.property)
  naturality _ _ _ := rfl

@[simp] theorem weightInclusion_refl :
    weightInclusion.{u} (le_refl n) = 𝟙 (weight n) := rfl

@[simp, reassoc] theorem weightInclusion_trans {i j k : ℤ} (h : i ≤ j) (h' : j ≤ k) :
    weightInclusion.{u} h ≫ weightInclusion h' = weightInclusion (h.trans h') := rfl

@[simp, reassoc] theorem weightInclusion_ι {i j : ℤ} (h : i ≤ j) :
    weightInclusion.{u} h ≫ weightι j = weightι i := rfl

instance {i j : ℤ} (h : i ≤ j) (X : MHSCat.{u}) : Mono ((weightInclusion h).app X) :=
  (mono_iff_injective _).mpr (Submodule.inclusion_injective (X.str.monoW h))

theorem exact_weightInclusion_grWeightπ (X : MHSCat.{u}) :
    Function.Exact (hom ((weightInclusion (show n - 1 ≤ n by omega)).app X)).toLinearMap
      (hom ((grWeightπ n).app X)).toLinearMap := by
  change Function.Exact (Submodule.inclusion (X.str.monoW (show n - 1 ≤ n by omega)))
    (Filtered.previous X.str.W n).mkQ
  rw [LinearMap.exact_iff, Submodule.range_inclusion, Submodule.ker_mkQ]
  rfl

/-- Consecutive steps and the graded quotient, with their Hodge structures. -/
def weightSequence (X : MHSCat.{u}) : ShortComplex MHSCat.{u} :=
  ShortComplex.mk ((weightInclusion (show n - 1 ≤ n by omega)).app X) ((grWeightπ n).app X)
    ((comp_eq_zero_iff ..).mpr (exact_weightInclusion_grWeightπ n X).linearMap_comp_eq_zero)

/-- The sequence `0 ⟶ Wₙ₋₁ X ⟶ Wₙ X ⟶ grₙ X ⟶ 0` is short exact. -/
theorem weightSequence_shortExact (X : MHSCat.{u}) : (weightSequence n X).ShortExact :=
  (shortExact_iff _).mpr
    ⟨Submodule.inclusion_injective (X.str.monoW (show n - 1 ≤ n by omega)),
      exact_weightInclusion_grWeightπ n X, (Filtered.previous X.str.W n).mkQ_surjective⟩

/-- Applying a weight step to a short exact sequence preserves short exactness in MHS. -/
theorem weight_shortExact (S : ShortComplex MHSCat.{u}) (h : S.ShortExact) :
    (S.map (weight n)).ShortExact := by
  obtain ⟨hi, he, hs⟩ := (shortExact_iff _).mp h
  exact (shortExact_iff _).mpr ((hom S.f).weight_shortExact (hom S.g) hi he hs n)

/-- Taking a weight graded piece preserves short exactness in MHS. -/
theorem grWeight_shortExact (S : ShortComplex MHSCat.{u}) (h : S.ShortExact) :
    (S.map (grWeight n)).ShortExact := by
  obtain ⟨hi, he, hs⟩ := (shortExact_iff _).mp h
  exact (shortExact_iff _).mpr ((hom S.f).grWeight_shortExact (hom S.g) hi he hs n)

instance weight_preservesHomology : (weight.{u} n).PreservesHomology :=
  ((Functor.exact_tfae (weight n)).out 1 3).mp (weight_shortExact n)

instance grWeight_preservesHomology : (grWeight.{u} n).PreservesHomology :=
  ((Functor.exact_tfae (grWeight n)).out 1 3).mp (grWeight_shortExact n)

instance : PreservesFiniteLimits (weight.{u} n) :=
  (weight n).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (weight.{u} n) :=
  (weight n).preservesFiniteColimits_of_preservesHomology

instance : PreservesFiniteLimits (grWeight.{u} n) :=
  (grWeight n).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (grWeight.{u} n) :=
  (grWeight n).preservesFiniteColimits_of_preservesHomology

/-- The weight step as a bundled exact functor. -/
def weightExact : MHSCat.{u} ⥤ₑ MHSCat.{u} := ExactFunctor.of (weight n)

/-- The weight graded piece as a bundled exact functor. -/
def grWeightExact : MHSCat.{u} ⥤ₑ MHSCat.{u} := ExactFunctor.of (grWeight n)

end Weights

section Hodge

variable (p : ℤ)

/-- The Hodge level functor to complex vector spaces. -/
def hodge : MHSCat.{u} ⥤ ModuleCat.{u} ℂ where
  obj X := ModuleCat.of ℂ (X.str.F p)
  map f := ModuleCat.ofHom ((hom f).hodgeMap p)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (LinearMap.id : X →ₗ[ℚ] X).baseChange ℂ x = x
    rw [LinearMap.baseChange_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((hom g).toLinearMap.comp (hom f).toLinearMap).baseChange ℂ x =
      (hom g).toLinearMap.baseChange ℂ ((hom f).toLinearMap.baseChange ℂ x)
    rw [LinearMap.baseChange_comp]
    rfl

instance : (hodge.{u} p).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change X.str.F p at x
    apply Subtype.ext
    change ((hom f).toLinearMap + (hom g).toLinearMap).baseChange ℂ x =
      (hom f).toLinearMap.baseChange ℂ x + (hom g).toLinearMap.baseChange ℂ x
    rw [LinearMap.baseChange_add]
    rfl

/-- Each Hodge level is exact as a functor to complex vector spaces. -/
theorem hodge_shortExact (S : ShortComplex MHSCat.{u}) (h : S.ShortExact) :
    (S.map (hodge p)).ShortExact := by
  obtain ⟨hi, he, hs⟩ := (shortExact_iff _).mp h
  obtain ⟨hi', he', hs'⟩ := (hom S.f).hodge_shortExact (hom S.g) hi he hs p
  exact ModuleCat.shortComplex_shortExact _ he' hi' hs'

instance hodge_preservesHomology : (hodge.{u} p).PreservesHomology :=
  ((Functor.exact_tfae (hodge p)).out 1 3).mp (hodge_shortExact p)

instance : PreservesFiniteLimits (hodge.{u} p) :=
  (hodge p).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (hodge.{u} p) :=
  (hodge p).preservesFiniteColimits_of_preservesHomology

/-- The Hodge level as a bundled exact functor. -/
def hodgeExact : MHSCat.{u} ⥤ₑ ModuleCat.{u} ℂ := ExactFunctor.of (hodge p)

end Hodge

end StackMHS.MHSCat
