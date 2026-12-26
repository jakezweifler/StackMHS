module

public import StackMHS.Hodge.Biproduct
public import StackMHS.Hodge.Strictness

/-!
# Detection of morphisms by a jointly injective family

Strictness implies that the filtrations on a subobject are precisely
the induced filtrations. Thus a rational map into an MHS is a morphism
as soon as its composites with a finite jointly injective family are.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace StackMHS.MHS.Hom

section

variable {U V W : Type u}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    {M : MHS U} {N : MHS V} {P : MHS W}

/-- Detect preservation of both filtrations after composition with
one injective Hodge morphism, using its strictness. -/
def ofPostcomp (f : U →ₗ[ℚ] V) (g : Hom N P) (h : Hom M P)
    (hg : Function.Injective g.toLinearMap) (he : g.toLinearMap.comp f = h.toLinearMap) :
    Hom M N where
  toLinearMap := f
  mapW n := by
    rintro _ ⟨x,hx,rfl⟩
    have hv : g.toLinearMap (f x) ∈ LinearMap.range g.toLinearMap ⊓ P.W n :=
      ⟨⟨_,rfl⟩, h.mapW n ⟨x,hx,(LinearMap.congr_fun he x).symm⟩⟩
    rw [← g.strictW] at hv
    obtain ⟨y,hy,e⟩ := hv
    exact hg e ▸ hy
  mapF n := by
    rintro _ ⟨x,hx,rfl⟩
    have hgc : Function.Injective (g.toLinearMap.baseChange ℂ) :=
      (Module.FaithfullyFlat.lTensor_injective_iff_injective ℚ ℂ _).mpr hg
    have e : (g.toLinearMap.baseChange ℂ).comp (f.baseChange ℂ) = h.toLinearMap.baseChange ℂ := by
      rw [← LinearMap.baseChange_comp, he]
    have hv : (g.toLinearMap.baseChange ℂ) ((f.baseChange ℂ) x) ∈
        LinearMap.range (g.toLinearMap.baseChange ℂ) ⊓ P.F n :=
      ⟨⟨_,rfl⟩, h.mapF n ⟨x,hx,(LinearMap.congr_fun e x).symm⟩⟩
    rw [← g.strictF] at hv
    obtain ⟨y,hy,he⟩ := hv
    exact hgc he ▸ hy

/-- Pair two morphisms with common source. -/
def pair (g : Hom M N) (h : Hom M P) : Hom M (N.prod P) :=
  ((N.inl P).comp g) + ((N.inr P).comp h)

@[simp] theorem pair_apply (g : Hom M N) (h : Hom M P) (x : U) :
    (pair g h).toLinearMap x = (g.toLinearMap x, h.toLinearMap x) := by
  change (g.toLinearMap x, (0 : W)) + ((0 : V), h.toLinearMap x) = _
  ext <;> simp

end

variable {U V : Type u} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {M : MHS U} {N : MHS V} {I : Type*} {Y : I → MHSCat.{u}}
    (f : U →ₗ[ℚ] V) (g : ∀ i, Hom N (Y i).str) (h : ∀ i, Hom M (Y i).str)
    (he : ∀ i x, (g i).toLinearMap (f x) = (h i).toLinearMap x)

include he in
theorem combineJoint (t : Finset I) :
    ∃ (A : MHSCat.{u}) (G : Hom N A.str) (H : Hom M A.str),
      (∀ x, G.toLinearMap (f x) = H.toLinearMap x) ∧
      ∀ y, G.toLinearMap y = 0 ↔ ∀ i ∈ t, (g i).toLinearMap y = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨MHSCat.of N, 0, 0, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨A, G, H, e, k⟩ := ih
    refine ⟨MHSCat.of ((Y a).str.prod A.str), (g a).pair G, (h a).pair H, ?_, ?_⟩
    · intro x
      rw [pair_apply, pair_apply, e, he]
    · intro y
      rw [pair_apply]
      change (_, _) = ((0 : Y a), (0 : A)) ↔ _
      simp only [Prod.mk.injEq, k, Finset.forall_mem_insert]

/-- Jointly injective finite families detect mixed Hodge morphisms. -/
def ofJoint [Finite I] (hg : ∀ y, (∀ i, (g i).toLinearMap y = 0) → y = 0) : Hom M N := by
  letI := Fintype.ofFinite I
  let G := (combineJoint f g h he Finset.univ).choose_spec.choose
  let H := (combineJoint f g h he Finset.univ).choose_spec.choose_spec.choose
  have hs := (combineJoint f g h he Finset.univ).choose_spec.choose_spec.choose_spec
  refine ofPostcomp f G H ((injective_iff_map_eq_zero _).mpr ?_) (LinearMap.ext hs.1)
  intro y hy
  exact hg y fun i => (hs.2 y).mp hy i (Finset.mem_univ i)

@[simp] theorem ofJoint_linear [Finite I] (hg : ∀ y, (∀ i, (g i).toLinearMap y = 0) → y = 0) :
    (ofJoint f g h he hg).toLinearMap = f := rfl

end StackMHS.MHS.Hom
