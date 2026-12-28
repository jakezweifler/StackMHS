module

public import StackMHS.Duality.GermRelative
public import StackMHS.Duality.GermSumCup
public import StackMHS.Hodge.Cx.HomScalar

/-!
# Cup product on invariant ordinary and supported germs

For an open part of the object space, take invariant ambient germs
modulo germs zero on the open. Supported sections are the invariant
cochains whose closed support is contained in the open. If the orbit
space is compact and the open is saturated this is the compact support
condition on the orbit space, even for a noncompact object space.
-/

@[expose] public noncomputable section

open Set
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Sections

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] (s t : C(R,X))
    {i j k : ℤ}

/-- Invariance with respect to two local projections of a relation. -/
abbrev fixed := ((pull s) - (pull t)).ker

instance stable_fixed : (fixed s t).Stable ℚ :=
  (Cx.Hom.linear_rat _).semi.stable_ker

theorem mem_fixed (c : (cochains X).E i) :
    c ∈ fixed s t i ↔ (pull s).f i c = (pull t).f i c :=
  sub_eq_zero

abbrev val : (fixed s t).cx ⟶ₖ cochains X := (fixed s t).ι

theorem val_fixed (c : (fixed s t).cx.E i) :
    (pull s).f i ((val s t).f i c) = (pull t).f i ((val s t).f i c) :=
  (mem_fixed s t _).mp ((fixed s t).val_mem c)

theorem val_injective (i : ℤ) : Function.Injective ((val s t).f i) :=
  (fixed s t).val_injective

abbrev supported (V : Set X) := (vanishing Vᶜ).comap (val s t)

instance stable_supported (V : Set X) : (supported s t V).Stable ℚ :=
  (Cx.Hom.linear_rat ((alongSubset Vᶜ).comp (val s t))).semi.stable_ker

theorem mem_supported (V : Set X) (c : (fixed s t).cx.E i) :
    c ∈ supported s t V i ↔ support ((val s t).f i c) ⊆ V := by
  change (val s t).f i c ∈ vanishing Vᶜ i ↔ _
  rw [mem_vanishing_iff, compl_compl]

theorem supported_mono {V W : Set X} (h : V ⊆ W) : supported s t V ≤ supported s t W :=
  fun _ _ hc => (mem_supported _ _ _ _).mpr (((mem_supported _ _ _ _).mp hc).trans h)

abbrev compacts (V : Set X) := (supported s t V).cx
abbrev ordinary (V : Set X) := (supported s t Vᶜ).quot

abbrev forget (V : Set X) : compacts s t V ⟶ₖ cochains X :=
  (val s t).comp (supported s t V).ι

theorem forget_injective (V : Set X) (i : ℤ) :
    Function.Injective ((forget s t V).f i) :=
  (val_injective s t i).comp (supported s t V).val_injective

theorem support_forget {V : Set X} (x : (compacts s t V).E i) :
    support ((forget s t V).f i x) ⊆ V :=
  (mem_supported s t V _).mp ((supported s t V).val_mem x)

abbrev read (V : Set X) : (fixed s t).cx ⟶ₖ ordinary s t V :=
  (supported s t Vᶜ).π

theorem read_surjective (V : Set X) (i : ℤ) : Function.Surjective ((read s t V).f i) :=
  (supported s t Vᶜ).π_surjective

theorem read_zero (V : Set X) (x : (fixed s t).cx.E i) :
    (read s t V).f i x = 0 ↔ ∀ y ∈ V, (eval y).f i ((val s t).f i x) = 0 := by
  rw [read, Cx.Subcomplex.π_eq_zero]
  change (val s t).f i x ∈ vanishing Vᶜᶜ i ↔ _
  rw [compl_compl, mem_vanishing]

variable {V W : Set X}

abbrev extend (h : V ⊆ W) : compacts s t V ⟶ₖ compacts s t W :=
  Cx.Subcomplex.inclusion (supported_mono s t h)

def restrict (h : V ⊆ W) : ordinary s t W ⟶ₖ ordinary s t V :=
  (supported s t Wᶜ).desc (read s t V) fun _ x hx =>
    ((supported s t Vᶜ).π_eq_zero x).mpr (supported_mono s t (compl_subset_compl.mpr h) _ hx)

theorem forget_extend (h : V ⊆ W) (x : (compacts s t V).E i) :
    (forget s t W).f i ((extend s t h).f i x) = (forget s t V).f i x := rfl

theorem restrict_read (h : V ⊆ W) (x : (fixed s t).cx.E i) :
    (restrict s t h).f i ((read s t W).f i x) = (read s t V).f i x := rfl

def fixedCup : Cx.Pairing (fixed s t).cx (fixed s t).cx (fixed s t).cx :=
  (product X).restrict (by
    intro i j k h x y hx hy
    rw [mem_fixed] at hx hy ⊢
    rw [pull_product, pull_product, hx, hy])

def supportedCup (V : Set X) :
    Cx.Pairing (fixed s t).cx (compacts s t V) (compacts s t V) :=
  ((fixedCup s t).pre (Cx.Hom.id _) (supported s t V).ι).codRestrict
    (supported s t V) (by
      intro i j k h x y
      apply (mem_supported _ _ _ _).mpr
      exact (support_product h ((val s t).f i x) ((forget s t V).f j y)).trans
        (inter_subset_right.trans (support_forget s t y)))

def cup (V : Set X) : Cx.Pairing (ordinary s t V) (compacts s t V) (compacts s t V) :=
  (supportedCup s t V).descLeft (supported s t Vᶜ) (by
    intro i j k h x hx y
    apply forget_injective s t V k
    rw [map_zero]
    apply GermSum.ext
    intro z
    rw [map_zero]
    apply (notMem_support _ _).mp
    intro hz
    have e := support_product h ((val s t).f i x) ((forget s t V).f j y) hz
    exact (mem_supported s t Vᶜ _).mp hx e.1 (support_forget s t y e.2))

theorem forget_cup (h : i+j=k) (x : (fixed s t).cx.E i) (y : (compacts s t V).E j) :
    (forget s t V).f k ((cup s t V).f h ((read s t V).f i x) y) =
    (product X).f h ((val s t).f i x) ((forget s t V).f j y) := rfl

theorem cup_natural (e : V ⊆ W) (h : i+j=k) (x : (ordinary s t W).E i)
    (y : (compacts s t V).E j) :
    (extend s t e).f k ((cup s t V).f h ((restrict s t e).f i x) y) =
      (cup s t W).f h x ((extend s t e).f j y) := by
  obtain ⟨x,rfl⟩ := read_surjective s t W i x
  exact forget_injective s t W k rfl

theorem cup_bilinear (V : Set X) : (cup s t V).Bilinear ℚ where
  left := fun _ _ _ h r x y => map_rat_smul (((cup s t V).f h).flip y) r x
  right := fun _ _ _ h r x y => map_rat_smul ((cup s t V).f h x) r y

end StackMHS.Betti.GermSum.Sections
