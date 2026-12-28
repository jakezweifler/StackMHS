module

public import StackMHS.Duality.GermMV
public import StackMHS.Duality.OpenPDMV
public import StackMHS.Duality.OpenPDGluing

/-!
# Checking duality on a finite cover by saturated opens

Compactness of the **ambient** orbit space will give a finite cover
by local action charts. The intersections with the open complement
can have noncompact closures in the complement. Only the compactly
supported variable of the pairing is extended by zero.
-/

@[expose] public noncomputable section

open Set Function AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cx

namespace StackMHS.Betti.GermSum.Sections

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {s t : C(R,X)}
    {V W U : Set X} {i j n : ℤ} (τ : Module.Dual ℚ ((compacts s t U).H n))

def adjoint (u : V ⊆ U) : ordinary s t V ⟶ₖ (compacts s t V).dual ℚ n :=
  dual.cup ((cup s t V).post (extend s t u))
    ((cup_bilinear s t V).post (Hom.linear_rat _)) τ

theorem adjoint_natural (v : V ⊆ U) (w : W ⊆ U) (e : V ⊆ W) :
    (dual.map n (extend s t e) (Hom.linear_rat _)).comp (adjoint τ w) =
      (adjoint τ v).comp (restrict s t e) := by
  apply Hom.ext
  intro i x
  apply LinearMap.ext
  intro y
  change dual.ev ((adjoint τ w).f i x) ((extend s t e).f _ y) =
    dual.ev ((adjoint τ v).f i ((restrict s t e).f i x)) y
  rw [adjoint, adjoint, dual.cup_apply, dual.cup_apply]
  obtain ⟨x,rfl⟩ := read_surjective s t W i x
  rfl

def tracePair (u : V ⊆ U) (e : i+j=n) :
    (ordinary s t V).H i →ₗ[ℚ] (compacts s t V).H j →ₗ[ℚ] ℚ :=
  ((cup s t V).HLinear (cup_bilinear _ _ _) e).compr₂
    (τ.comp ((extend s t u).H n).toRatLinearMap)

theorem bijective_tracePair_iff (u : V ⊆ U) (e : i+j=n) :
    Bijective (tracePair τ u e) ↔ Bijective ((adjoint τ u).H i) := by
  rw [adjoint, dual.bijective_cup_iff e]
  have eq : tracePair τ u e = (((cup s t V).post (extend s t u)).HLinear
      ((cup_bilinear _ _ _).post (Hom.linear_rat _)) e).compr₂ τ := by
    ext x y
    exact congrArg τ (Pairing.post_H_apply _ _ _ _ _).symm
  rw [eq]

theorem adjoint_empty : (adjoint τ (empty_subset U)).Qiso := by
  apply Hom.qiso_of_bijective
  intro i
  have a (x : (ordinary s t ∅).E i) : x = 0 := by
    obtain ⟨x,rfl⟩ := read_surjective s t _ _ x
    exact (read_zero _ _ _ _).mpr fun _ h => h.elim
  have b (x : (compacts s t ∅).E (n-i)) : x = 0 := by
    apply forget_injective s t ∅ _
    rw [map_zero]
    apply GermSum.ext
    intro y
    rw [map_zero]
    exact (notMem_support _ _).mp fun hy => (support_forget _ _ x hy).elim
  have d : Subsingleton (((compacts s t ∅).dual ℚ n).E i) := by
    constructor
    intro φ ψ
    apply LinearMap.ext
    intro x
    change dual.ev φ x = dual.ev ψ x
    rw [b x, map_zero, map_zero]
  exact ⟨fun x y _ => (a x).trans (a y).symm, fun _ => ⟨0,d.elim ..⟩⟩

theorem adjoint_union (hs : Splits s t V W) (hc : Splits s t Vᶜ Wᶜ)
    (u : V ∪ W ⊆ U)
    (hv : (adjoint τ (subset_union_left.trans u)).Qiso)
    (hw : (adjoint τ (subset_union_right.trans u)).Qiso)
    (hi : (adjoint τ (inter_subset_left.trans (subset_union_left.trans u) :
      V ∩ W ⊆ U)).Qiso) : (adjoint τ u).Qiso := by
  have l := subset_union_left.trans u
  have r := subset_union_right.trans u
  have c : V ∩ W ⊆ U := inter_subset_left.trans l
  exact dual.qiso_union (ordinary_shortExact hc) (compact_shortExact hs)
    (Hom.linear_rat _) (Hom.linear_rat _) (Hom.linear_rat _) (Hom.linear_rat _)
    (adjoint_natural τ l u _) (adjoint_natural τ r u _)
    (adjoint_natural τ c l _) (adjoint_natural τ c r _) hv hw hi

open OpenPD.Gluing

/-- On the open complement of a compact orbit space, it suffices to check
a trace on saturated opens inside members of a finite slice cover.
Here the trace is a single functional, restricted by extension by zero. -/
theorem adjoint_finite {B : Set X → Prop}
    (spl : ∀ {V W : Set X}, IsOpen V → IsOpen W → Saturated s t V → Saturated s t W →
      Splits s t V W ∧ Splits s t Vᶜ Wᶜ)
    (op : ∀ V, B V → IsOpen V) (sat : ∀ V, B V → Saturated s t V)
    (loc : ∀ V, B V → ∀ W : Set X, W ⊆ V → IsOpen W → Saturated s t W →
      ∀ e : W ⊆ U, ∀ (i j : ℤ) (a : i+j=n), Bijective (tracePair τ e a))
    (g : Generated B V) (u : V ⊆ U) : (adjoint τ u).Qiso := by
  induction g with
  | empty => exact adjoint_empty τ
  | @insert V W hv hw ih =>
    have hv' := sat V hv
    have hw' : Saturated s t W := by
      clear ih u
      induction hw with
      | empty => exact fun _ => Iff.rfl
      | insert h _ ih => exact (sat _ h).union ih
    have ho := op _ hv
    have hp := hw.isOpen op
    have h := spl ho hp hv' hw'
    refine adjoint_union τ h.1 h.2 u ?_ (ih (subset_union_right.trans u)) ?_
    · intro i
      exact (bijective_tracePair_iff τ _ (show i+(n-i)=n by omega)).mp
        (loc _ hv _ Subset.rfl ho hv' _ _ _ _)
    · intro i
      exact (bijective_tracePair_iff τ _ (show i+(n-i)=n by omega)).mp
        (loc _ hv _ inter_subset_left (ho.inter hp) (hv'.inter hw') _ _ _ _)

theorem splits_both {S : Scheme.{0}} {b : S.pt ℂ}
    {Y : CategoryTheory.SimplicialObject (AlgebraicGeometry.SFT S)}
    {h : Faces Y} {c : (cochains (level b Y 0)).E 0} (hn : Normalized b h c)
    {V W : Set (level b Y 0)} (o : IsOpen V) (p : IsOpen W)
    (hv : Saturated (drop b Y 0) (tip b Y) V)
    (hw : Saturated (drop b Y 0) (tip b Y) W) :
    Splits (drop b Y 0) (tip b Y) V W ∧ Splits (drop b Y 0) (tip b Y) Vᶜ Wᶜ :=
  ⟨splits_of_cutoff hn hv hw (.inl ⟨o,p⟩),
    splits_of_cutoff hn hv.compl hw.compl (.inr ⟨o.isClosed_compl,p.isClosed_compl⟩)⟩

end StackMHS.Betti.GermSum.Sections
