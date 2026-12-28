module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-!
# Removing the image of the bad locus of a generically étale morphism

The map need only be quasi-finite on a dense open of its source. Over
a generic point any point specializes from that open inside the same
fiber. But the latter is a Jacobson space and a point of the good open
is isolated in the fiber, hence closed there. Thus the bad image misses
all generic points, even after closure.
-/

public section

open CategoryTheory Topology TopologicalSpace Set AlgebraicGeometry

namespace StackMHS.Geometry

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem specializes_of_closure_range [T0Space X] [QuasiSober X] [NoetherianSpace X]
    {f : X → Y} (hf : Continuous f) {y : Y} (hy : y ∈ closure (range f)) :
    ∃ x, f x ⤳ y := by
  have h : range f ⊆ closure (f '' genericPoints X) := by
    rintro _ ⟨x,rfl⟩
    exact image_closure_subset_closure_image hf ⟨x,by rw [genericPoints.closure]; trivial,rfl⟩
  have m := closure_minimal h isClosed_closure hy
  have fin := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image f
  rw [← biUnion_of_singleton (f '' genericPoints X), fin.closure_biUnion] at m
  obtain ⟨_,⟨x,_,rfl⟩,hxy⟩ := mem_iUnion₂.mp m
  exact ⟨x,specializes_iff_mem_closure.mpr hxy⟩

theorem specializes_generic [T0Space Y] {x y : Y} (hy : y ∈ genericPoints Y)
    (h : x ⤳ y) : x = y :=
  Inseparable.eq (h.antisymm (specializes_iff_closure_subset.mpr
    (hy.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp h))))

theorem nowhereDense_bad_image [T0Space X] [QuasiSober X] [NoetherianSpace X]
    [T0Space Y] [QuasiSober Y] {f : X → Y} (hf : Continuous f)
    {T : Set X} (ho : IsOpen T) (hd : Dense T)
    (h : ∀ x ∈ T, ∀ z, x ⤳ z → f x = f z → x = z) :
    IsNowhereDense (f '' Tᶜ) := by
  have hbad : Disjoint (genericPoints Y) (closure (f '' Tᶜ)) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hcl
    have := ho.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
    rw [show f '' Tᶜ = range (f ∘ (Subtype.val : (Tᶜ : Set X) → X)) by
      rw [Set.range_comp, Subtype.range_val]] at hcl
    obtain ⟨z,hz⟩ := specializes_of_closure_range (hf.comp continuous_subtypeVal) hcl
    have := ho.isOpenEmbedding_subtypeVal.quasiSober
    obtain ⟨x,hx⟩ := specializes_of_closure_range (continuous_subtypeVal (p := (· ∈ T)))
      (y := z.val) (by rw [Subtype.range_val]; exact hd _)
    have e : f z.val = y := specializes_generic hy hz
    have u : x.val = z.val :=
      h _ x.property _ hx ((specializes_generic hy ((hx.map hf).trans hz)).trans e.symm)
    exact z.property (u ▸ x.property)
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have d : Dense (genericPoints Y) := dense_iff_closure_eq.mpr genericPoints.closure
  obtain ⟨x,hx,hg⟩ := d.inter_open_nonempty _ isOpen_interior ⟨y,hy⟩
  exact Set.disjoint_left.mp hbad hg (interior_subset hx)

end

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType f]

theorem eq_of_specializes_on_discrete (T : X.Opens)
    [LocallyQuasiFinite (T.ι ≫ f)] (x : X) (hx : x ∈ T) (z : X) (hs : x ⤳ z)
    (he : f x = f z) : x = z := by
  let F := f ⁻¹' {f z}
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f z)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f z))))
  have : JacobsonSpace (f.fiber (f z)) :=
    LocallyOfFiniteType.jacobsonSpace (f.fiberToSpecResidueField _)
  have : JacobsonSpace F := JacobsonSpace.of_isOpenEmbedding (f.fiberHomeo (f z)).symm.isOpenEmbedding
  let a : F := ⟨x,he⟩
  let b : F := ⟨z,rfl⟩
  have ha : IsOpen ({a} : Set F) := by
    obtain ⟨O,o,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      ((T.ι ≫ f).isDiscrete_preimage_singleton (f z)) ⟨x,hx⟩ he
    have k : (Subtype.val : F → X) ⁻¹' (T.ι '' O) = {a} := by
      ext w
      constructor
      · rintro ⟨u,hu,hw⟩
        have eq : u ∈ O ∩ (T.ι ≫ f) ⁻¹' {f z} := ⟨hu,by
          change f (T.ι u) = f z
          rw [hw]; exact w.property⟩
        rw [e] at eq
        change u = _ at eq
        subst u
        exact Subtype.ext hw.symm
      · rintro rfl
        exact ⟨⟨x,hx⟩,(show (⟨x,hx⟩ : T) ∈ O ∩ (T.ι ≫ f) ⁻¹' {f z} by rw [e]; rfl).1,rfl⟩
    exact k ▸ (T.ι.isOpenMap _ o).preimage continuous_subtypeVal
  have hab : a ⤳ b := IsInducing.subtypeVal.specializes_iff.mp hs
  have hcl := isClosed_singleton_of_isLocallyClosed_singleton ha.isLocallyClosed
  have hb := specializes_iff_mem_closure.mp hab
  rw [hcl.closure_eq] at hb
  exact congrArg Subtype.val (show b = a from hb).symm

theorem nowhereDense_image_of_generically_quasiFinite [IsNoetherian X]
    (T : X.Opens) (h : Dense (T : Set X)) [LocallyQuasiFinite (T.ι ≫ f)] :
    IsNowhereDense (f '' (T : Set X)ᶜ) :=
  nowhereDense_bad_image f.continuous T.isOpen h (eq_of_specializes_on_discrete f T)

end StackMHS.Geometry
