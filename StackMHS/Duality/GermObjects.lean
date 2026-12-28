module

public import StackMHS.Duality.GermNerve
public import StackMHS.Duality.GermSliceChart
public import StackMHS.Duality.GermGlue

/-!
# Invariant sections on the objects of a scheme groupoid

Transport cochains along the object and arrow isomorphisms of the
chosen nerve. The transport respects supports, extension and cup.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Set
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum

open Sections Slice

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {i : ℤ}

theorem homeo_pull_bijective (e : X ≃ₜ Y) (i : ℤ) :
    Function.Bijective ((pull (homeoMap e)).f i) := by
  have he : (homeoMap e.symm).comp (homeoMap e) = ContinuousMap.id X :=
    ContinuousMap.ext e.symm_apply_apply
  have he' : (homeoMap e).comp (homeoMap e.symm) = ContinuousMap.id Y :=
    ContinuousMap.ext e.apply_symm_apply
  constructor
  · apply Function.LeftInverse.injective (g := (pull (homeoMap e.symm)).f i)
    intro x
    rw [← pull_comp_apply, he', pull_id]
    rfl
  · intro y
    refine ⟨(pull (homeoMap e.symm)).f i y, ?_⟩
    rw [← pull_comp_apply, he, pull_id]
    rfl

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (b : S.pt ℂ)

abbrev objPull := pull (homeoMap (objHomeo G b))
abbrev arrPull := pull (homeoMap (arrHomeo G b))
abbrev objFixed := fixed (src G b) (tgt G b)
abbrev levelFixed := fixed (drop b (nerve G) 0) (tip b (nerve G))

theorem objPull_fixed (c : (cochains (space G b)).E i) :
    (objPull G b).f i c ∈ levelFixed G b i ↔ c ∈ objFixed G b i := by
  rw [levelFixed, objFixed, mem_fixed, mem_fixed]
  have e : (homeoMap (objHomeo G b)).comp (drop b (nerve G) 0) =
      (src G b).comp (homeoMap (arrHomeo G b)) := ContinuousMap.ext (objHomeo_drop G b)
  have e' : (homeoMap (objHomeo G b)).comp (tip b (nerve G)) =
      (tgt G b).comp (homeoMap (arrHomeo G b)) := ContinuousMap.ext (objHomeo_tip G b)
  rw [objPull, ← pull_comp_apply, ← pull_comp_apply, e, e', pull_comp_apply, pull_comp_apply]
  exact (homeo_pull_bijective _ i).1.eq_iff

def toLevel : (objFixed G b).cx ⟶ₖ (levelFixed G b).cx :=
  (objPull G b).restrict (fun _ _ hx => (objPull_fixed G b _).mpr hx)

theorem toLevel_bijective (i : ℤ) : Function.Bijective ((toLevel G b).f i) := by
  constructor
  · intro x y e
    exact (objFixed G b).val_ext ((homeo_pull_bijective (objHomeo G b) i).1
      (congrArg ((levelFixed G b).val (i := i)) e))
  · intro y
    obtain ⟨x,hx⟩ := (homeo_pull_bijective (objHomeo G b) i).2 ((levelFixed G b).val y)
    have h : x ∈ objFixed G b i := (objPull_fixed G b x).mp (hx.symm ▸ (levelFixed G b).val_mem y)
    exact ⟨(objFixed G b).sub _ h, (levelFixed G b).val_ext hx⟩

abbrev objSupp (V : Set (space G b)) := supported (src G b) (tgt G b) V
abbrev levelSupp (V : Set (space G b)) :=
  supported (drop b (nerve G) 0) (tip b (nerve G)) (objHomeo G b ⁻¹' V)

theorem toLevel_mem (V : Set (space G b)) (x : (objFixed G b).cx.E i) :
    (toLevel G b).f i x ∈ levelSupp G b V i ↔ x ∈ objSupp G b V i := by
  rw [levelSupp, objSupp, mem_supported, mem_supported]
  change support ((pull (homeoMap (objHomeo G b))).f i ((objFixed G b).val x)) ⊆ _ ↔ _
  rw [support_pull_eq (homeoMap (objHomeo G b)) (objHomeo G b).isLocalHomeomorph]
  exact (objHomeo G b).surjective.preimage_subset_preimage_iff

def toLevelSupported (V : Set (space G b)) : (objSupp G b V).cx ⟶ₖ (levelSupp G b V).cx :=
  (toLevel G b).restrict (fun _ _ hx => (toLevel_mem G b V _).mpr hx)

def toLevelOrdinary (V : Set (space G b)) : ordinary (src G b) (tgt G b) V ⟶ₖ
    ordinary (drop b (nerve G) 0) (tip b (nerve G)) (objHomeo G b ⁻¹' V) :=
  (toLevel G b).mapQuot (fun _ _ hx => (toLevel_mem G b Vᶜ _).mpr hx)

theorem toLevelSupported_bijective (V : Set (space G b)) (i : ℤ) :
    Function.Bijective ((toLevelSupported G b V).f i) := by
  constructor
  · intro x y e
    exact (objSupp G b V).val_ext ((toLevel_bijective G b i).1
      (congrArg ((levelSupp G b V).val (i := i)) e))
  · intro y
    obtain ⟨x,hx⟩ := (toLevel_bijective G b i).2 ((levelSupp G b V).val y)
    have h : x ∈ objSupp G b V i := (toLevel_mem G b V x).mp (hx.symm ▸ (levelSupp G b V).val_mem y)
    exact ⟨(objSupp G b V).sub _ h, (levelSupp G b V).val_ext hx⟩

theorem toLevelOrdinary_bijective (V : Set (space G b)) (i : ℤ) :
    Function.Bijective ((toLevelOrdinary G b V).f i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := (objSupp G b Vᶜ).π_surjective x
    exact ((objSupp G b Vᶜ).π_eq_zero _).mpr ((toLevel_mem G b Vᶜ x).mp
      (((levelSupp G b Vᶜ).π_eq_zero _).mp hx))
  · intro y
    obtain ⟨y,rfl⟩ := (levelSupp G b Vᶜ).π_surjective y
    obtain ⟨x,rfl⟩ := (toLevel_bijective G b i).2 y
    exact ⟨(objSupp G b Vᶜ).π.f i x, rfl⟩

theorem toLevel_cup (V : Set (space G b)) :
    (cup (src G b) (tgt G b) V).Maps
      (cup (drop b (nerve G) 0) (tip b (nerve G)) (objHomeo G b ⁻¹' V))
      (toLevelOrdinary G b V) (toLevelSupported G b V) (toLevelSupported G b V) := by
  intro i j k h x y
  obtain ⟨x,rfl⟩ := read_surjective _ _ _ _ x
  exact forget_injective (drop b (nerve G) 0) (tip b (nerve G)) (objHomeo G b ⁻¹' V) k
    (pull_product (homeoMap (objHomeo G b)) h ((objFixed G b).val x)
      ((Sections.forget (src G b) (tgt G b) V).f j y))

variable {G b} {V W : Set (space G b)}

theorem level_saturated (h : Saturated (src G b) (tgt G b) V) :
    Saturated (drop b (nerve G) 0) (tip b (nerve G)) (objHomeo G b ⁻¹' V) := by
  intro r
  rw [mem_preimage, mem_preimage, objHomeo_tip, objHomeo_drop]
  exact h (arrHomeo G b r)

set_option maxHeartbeats 600000 in
theorem split_objects (h : Splits (drop b (nerve G) 0) (tip b (nerve G))
    (objHomeo G b ⁻¹' V) (objHomeo G b ⁻¹' W)) :
    Splits (src G b) (tgt G b) V W := by
  intro i x hx
  obtain ⟨a,b',ha,hb,eq⟩ := h i _ ((toLevel_mem G b (V ∪ W) x).mpr hx)
  obtain ⟨a,rfl⟩ := (toLevel_bijective G b i).2 a
  obtain ⟨b',rfl⟩ := (toLevel_bijective G b i).2 b'
  exact ⟨a,b',(toLevel_mem G b V a).mp ha,(toLevel_mem G b W b').mp hb,
    (toLevel_bijective G b i).1 (by rw [map_sub]; exact eq)⟩

theorem split_objects_both [Etale (source G).hom]
    {c : (cochains (level b (nerve G) 0)).E 0} (hn : Normalized b (nerve_faces G) c)
    (o : IsOpen V) (p : IsOpen W) (hv : Saturated (src G b) (tgt G b) V)
    (hw : Saturated (src G b) (tgt G b) W) :
    Splits (src G b) (tgt G b) V W ∧ Splits (src G b) (tgt G b) Vᶜ Wᶜ := by
  have a := splits_both hn (o.preimage (objHomeo G b).continuous)
    (p.preimage (objHomeo G b).continuous) (level_saturated hv) (level_saturated hw)
  exact ⟨split_objects a.1,split_objects a.2⟩

end StackMHS.Betti.GermSum
