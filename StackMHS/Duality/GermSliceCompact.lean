module

public import StackMHS.Duality.GermSumComposition
public import StackMHS.Duality.GermSections

/-!
# Compact supports and finite symmetries on an open chart

Here compactness means compactness of the actual closed support of
a cochain of germs in the object space of the chart.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {i j k : ℤ}

def compactSupport (X : Type) [TopologicalSpace X] : (cochains X).Subcomplex where
  obj i :=
    { carrier := {c | IsCompact (support c)}
      zero_mem' := by change IsCompact (support (0 : (cochains X).E i)); simp
      add_mem' := fun {c d} hc hd =>
        (IsCompact.union hc hd).of_isClosed_subset (isClosed_support _) (support_add c d)
      neg_mem' := by
        intro c hc
        refine IsCompact.of_isClosed_subset hc (isClosed_support _) ?_
        intro x
        simp [mem_support] }
  d_mem {i j} h {x} hx := IsCompact.of_isClosed_subset hx (isClosed_support _) (support_d _ h)

theorem mem_compactSupport (c : (cochains X).E i) :
    c ∈ compactSupport X i ↔ IsCompact (support c) := Iff.rfl

instance stable_compactSupport (X : Type) [TopologicalSpace X] :
    (compactSupport X).Stable ℚ where
  smul_mem {i} r {x} hx := by
    refine IsCompact.of_isClosed_subset hx (isClosed_support _) ?_
    intro y
    contrapose
    rw [notMem_support, notMem_support]
    intro h
    have hv : x ∈ vanishing {y} i := (mem_vanishing _ _).mpr (by simpa)
    have ht := (Cx.Hom.linear_rat (alongSubset {y})).semi.stable_ker
    exact (mem_vanishing _ _).mp (ht.smul_mem r hv) y rfl

abbrev compact (X : Type) [TopologicalSpace X] := (compactSupport X).cx

abbrev val (X : Type) [TopologicalSpace X] := (compactSupport X).ι

theorem compact_val (c : (compact X).E i) : IsCompact (support ((val X).f i c)) :=
  (compactSupport X).val_mem c

abbrev homeoMap (g : X ≃ₜ Y) : C(X,Y) := ⟨g,g.continuous⟩

def compactPull (g : X ≃ₜ Y) : compact Y ⟶ₖ compact X :=
  (pull (homeoMap g)).restrict (A := compactSupport Y) (B := compactSupport X)
    (fun _ c hc => (g.isProperMap.isCompact_preimage hc).of_isClosed_subset
      (isClosed_support _) (support_pull _ c))

theorem val_compactPull (g : X ≃ₜ Y) (c : (compact Y).E i) :
    (val X).f i ((compactPull g).f i c) = (pull (homeoMap g)).f i ((val Y).f i c) :=
  rfl

def compactCup (X : Type) [TopologicalSpace X] :
    Cx.Pairing (cochains X) (compact X) (compact X) :=
  ((product X).pre (Cx.Hom.id _) (val X)).codRestrict (compactSupport X)
    (fun _ _ _ h x y => (compact_val y).of_isClosed_subset (isClosed_support _)
      ((support_product h x _).trans inter_subset_right))

theorem val_compactCup (h : i+j=k) (x : (cochains X).E i) (y : (compact X).E j) :
    (val X).f k ((compactCup X).f h x y) =
      (product X).f h x ((val X).f j y) := rfl

theorem compactPull_cup (g : X ≃ₜ Y) (h : i+j=k) (x : (cochains Y).E i) (y : (compact Y).E j) :
    (compactPull g).f k ((compactCup Y).f h x y) =
      (compactCup X).f h ((pull (homeoMap g)).f i x) ((compactPull g).f j y) :=
  (compactSupport X).val_ext (pull_product (homeoMap g) h x ((val Y).f j y))

/-- Covariant sum along a local homeomorphism on compactly supported cochains. -/
def compactPush [T2Space X] [MetrizableSpace Y] (f : C(X,Y)) (hf : IsLocalHomeomorph f) :
    compact X ⟶ₖ compact Y where
  f _ :=
    { toFun c := (compactSupport Y).sub _ (compact_push f hf (compact_val c))
      map_zero' := (compactSupport Y).val_ext (push_zero f hf (properSupport_of_compact _ (by simp)))
      map_add' c d := (compactSupport Y).val_ext (push_add f hf _ _
        (properSupport_of_compact f (compact_val c))
        (properSupport_of_compact f (compact_val d))
        (properSupport_of_compact f (compact_val (c+d)))) }
  comm h c := (compactSupport Y).val_ext
    (push_d f hf _ (properSupport_of_compact f (compact_val c)) h).symm

theorem compactPush_id [MetrizableSpace X] :
    compactPush (.id X) IsOpenEmbedding.id.isLocalHomeomorph = Cx.Hom.id _ :=
  Cx.Hom.ext fun _ c => (compactSupport X).val_ext (push_id ((val X).f _ c))

theorem compactPush_comp [T2Space X] [MetrizableSpace Y] [MetrizableSpace Z]
    (f : C(X,Y)) (hf : IsLocalHomeomorph f) (g : C(Y,Z)) (hg : IsLocalHomeomorph g) :
    compactPush (g.comp f) (hg.comp hf) = (compactPush g hg).comp (compactPush f hf) :=
  Cx.Hom.ext fun _ c => (compactSupport Z).val_ext
    (push_comp f hf g hg _ (properSupport_of_compact _ (compact_val c)))

variable {Γ : Type*}

/-- The common fixed subspace of the induced rational cohomology maps. -/
def fixedH {A : Cx.{0}} [A.Scalar ℚ] (F : Γ → (A ⟶ₖ A)) (i : ℤ) :
    Submodule ℚ (A.H i) where
  carrier := {x | ∀ g, (F g).H i x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' r _ hx g := by rw [map_rat_smul, hx g]

variable [Group Γ] (ρ : Γ →* (X ≃ₜ X))

abbrev fixedOrdinary := fixedH (fun g => pull (homeoMap (ρ g)))
abbrev fixedCompact := fixedH (fun g => compactPull (ρ g))

end StackMHS.Betti.GermSum.Slice
