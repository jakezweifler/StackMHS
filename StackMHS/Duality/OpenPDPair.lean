module

public import StackMHS.Duality.OpenPDZones
public import StackMHS.Duality.OpenPDGluing
public import StackMHS.Betti.Singular.ZoneSupport

/-!
# The pairing on opens by cup product and trace

Use one trace on the ambient support zone. Representatives of the adjoint
then commute strictly with restriction and dual extension by zero.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp

namespace StackMHS.Betti.OpenPD

open Cx

variable {X : Type} [TopologicalSpace X] {B S T : Set X}
  {K : Type} [Field K] {i k n : ℤ}

omit [TopologicalSpace X] in
lemma mul_le (h : S ⊆ B) : ord S * supp S ≤ supp B :=
  (Zone.mul_rel_le (W := Sᶜ) (r := ord S) (compl_compl S).le).trans (supp_mono h)

lemma linear_incl (K : Type) [Field K] (h : S ⊆ T) :
    (incl (A := K) h).Linear K := relax_linear K _

variable (τ : L K B n →ₗ[K] K)

/-- The adjoint of cup product on germs evaluated against the trace. -/
def chain (h : S ⊆ B) : cx K (ord S) ⟶ₖ (cx K (supp S)).dual K n :=
  dual.cup (cupZ K (mul_le h)) (cupZ_bilin _) τ

lemma linear_chain (h : S ⊆ B) : (chain τ h).Linear K :=
  dual.linear_cup _ _ _

lemma chain_natural (hs : S ⊆ B) (ht : T ⊆ B) (u : S ⊆ T) :
    (dual.map n (incl u) (linear_incl K u)).comp (chain τ ht) =
      (chain τ hs).comp (res u) := by
  apply Hom.ext
  intro i x
  apply LinearMap.ext
  intro y
  change dual.ev ((chain τ ht).f i x) ((incl u).f _ y) =
    dual.ev ((chain τ hs).f i ((res u).f i x)) y
  rw [chain,chain,dual.cup_apply,dual.cup_apply]
  obtain ⟨a,ha,rfl⟩ := elt_surj x
  obtain ⟨b,hb,rfl⟩ := elt_surj y
  rw [incl_elt,res,relax_elt,cupZ_elt,cupZ_elt]

/-- The ordinary class is on the left and the compactly supported class on the right. -/
def pair (h : S ⊆ B) (e : i+k=n) : H K (ord S) i →ₗ[K] L K S k →ₗ[K] K :=
  (cupZH (mul_le h) e).compr₂ τ

lemma pair_apply (h : S ⊆ B) (e : i+k=n) (x : H K (ord S) i) (y : L K S k) :
    pair τ h e x y = τ (send h (cupZH (mul_le (Subset.rfl (s := S))) e x y)) := by
  rw [send,relaxH_cup]
  rfl

lemma pair_natural (hs : S ⊆ B) (ht : T ⊆ B) (u : S ⊆ T)
    (e : i+k=n) (x : H K (ord T) i) (y : L K S k) :
    pair τ hs e (relaxH (ord_le_ord u) x) y = pair τ ht e x (send u y) := by
  change τ (cupZH _ e _ _) = τ (cupZH _ e _ (relaxH _ y))
  rw [cup_relaxH_left,cup_relaxH_right]

lemma equiv_chain (h : S ⊆ B) (e : i+k=n) (x : H K (ord S) i) (y : L K S k) :
    dual.equiv _ K e ((chain τ h).H i x) y = pair τ h e x y :=
  dual.equiv_cup _ _ _ _ _ _

lemma bijective_pair_iff (h : S ⊆ B) (e : i+k=n) :
    Bijective (pair τ h e) ↔ Bijective ((chain τ h).H i) :=
  (dual.bijective_cup_iff e _ _ _).symm

/-- Perfectness on opens contained in the support region. -/
def Perfect (S : Set X) : Prop := ∀ h : S ⊆ B, (chain τ h).Qiso

lemma perfect_iff (h : S ⊆ B) :
    Perfect τ S ↔ ∀ (i k : ℤ) (e : i+k=n), Bijective (pair τ h e) := by
  constructor
  · exact fun p i _ e => (bijective_pair_iff τ h e).mpr (p h i)
  · exact fun p _ i => (bijective_pair_iff τ h (show i+(n-i)=n by omega)).mp (p _ _ _)

lemma perfect_empty : Perfect τ ∅ := by
  intro h
  apply Hom.qiso_of_bijective
  intro i
  have e : Subsingleton ((cx K (ord (∅ : Set X))).E i) :=
    ⟨fun _ _ => at_ext fun _ hx => hx.elim⟩
  have v (a : (cx K (supp (∅ : Set X))).E (n-i)) : a = 0 :=
    eq_zero_of_at fun x _ => atPt_bd (r := supp ∅) (show x ∉ (∅ : Set X) from notMem_empty _) _
  have d : Subsingleton (((cx K (supp (∅ : Set X))).dual K n).E i) := by
    constructor
    intro φ ψ
    apply LinearMap.ext
    intro a
    change dual.ev φ a = dual.ev ψ a
    rw [v a,map_zero,map_zero]
  exact ⟨fun _ _ _ => e.elim ..,fun _ => ⟨0,d.elim ..⟩⟩

lemma perfect_gluing [MetrizableSpace X] [CompactSpace X] : Gluing (Perfect τ) where
  empty := perfect_empty τ
  union {S T} o p a b d h := by
    have l := subset_union_left.trans h
    have r := subset_union_right.trans h
    have c : S ∩ T ⊆ B := inter_subset_left.trans l
    exact dual.qiso_union (ord_shortExact K o p) (supp_shortExact K o p)
      (linear_incl K _) (linear_incl K _) (linear_incl K _) (linear_incl K _)
      (chain_natural τ l h _) (chain_natural τ r h _)
      (chain_natural τ c l _) (chain_natural τ c r _) (a l) (b r) (d c)
  disjoint V o p d h := by
    have sub (j : ℕ) := (subset_iUnion V j).trans h
    exact dual.qiso_iUnion (fun j => res (subset_iUnion V j))
      (fun j => incl (subset_iUnion V j)) (fun _ => linear_incl K _)
      (ord_disjoint K V o d) (supp_disjoint K V o d)
      (fun j => chain_natural τ (sub j) h _) (fun j => p j (sub j))

end StackMHS.Betti.OpenPD
