module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Open-set induction from Mayer–Vietoris and disjoint unions

A compact exhaustion gives closed annuli with open enlargements.
Enlargements of annuli of the same parity are disjoint. This reduces
gluing over arbitrary open covers to finite unions and countable
disjoint unions, avoiding inverse limits in cohomology.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace StackMHS.Betti.OpenPD

variable {X : Type*} [TopologicalSpace X]

structure Gluing (P : Set X → Prop) : Prop where
  empty : P ∅
  union {S T : Set X} : IsOpen S → IsOpen T → P S → P T → P (S ∩ T) → P (S ∪ T)
  disjoint (f : ℕ → Set X) : (∀ n, IsOpen (f n)) → (∀ n, P (f n)) →
    Pairwise (fun i j => Disjoint (f i) (f j)) → P (⋃ n, f n)

namespace Gluing

variable {P B : Set X → Prop} {S T : Set X}

/-- Finite unions of members of a family. -/
inductive Generated (B : Set X → Prop) : Set X → Prop where
  | empty : Generated B ∅
  | insert {V W} : B V → Generated B W → Generated B (V ∪ W)

omit [TopologicalSpace X] in
lemma Generated.union (hS : Generated B S) (hT : Generated B T) : Generated B (S ∪ T) := by
  induction hS with
  | empty => simpa using hT
  | insert h _ ih => rw [union_assoc]; exact .insert h ih

lemma Generated.isOpen (o : ∀ V, B V → IsOpen V) (h : Generated B S) : IsOpen S := by
  induction h with
  | empty => exact isOpen_empty
  | insert hv _ ih => exact (o _ hv).union ih

omit [TopologicalSpace X] in
lemma Generated.inter_left (c : ∀ {V W}, B V → B W → B (V ∩ W))
    (hS : B S) (hT : Generated B T) : Generated B (S ∩ T) := by
  induction hT with
  | empty => simp [Generated.empty]
  | insert h _ ih => rw [inter_union_distrib_left]; exact .insert (c hS h) ih

omit [TopologicalSpace X] in
lemma Generated.inter (c : ∀ {V W}, B V → B W → B (V ∩ W))
    (hS : Generated B S) (hT : Generated B T) : Generated B (S ∩ T) := by
  induction hS with
  | empty => simp [Generated.empty]
  | insert h _ ih =>
    rw [union_inter_distrib_right]
    exact (Generated.inter_left c h hT).union ih

lemma finite (g : Gluing P) (o : ∀ V, B V → IsOpen V)
    (c : ∀ {V W}, B V → B W → B (V ∩ W)) (b : ∀ V, B V → P V)
    (h : Generated B S) : P S := by
  induction h with
  | empty => exact g.empty
  | @insert V W hV hW ih =>
    apply g.union (o V hV) (hW.isOpen o) (b V hV) ih
    clear ih
    induction hW generalizing V with
    | empty => simpa using g.empty
    | @insert A D hA hD ih =>
      rw [inter_union_distrib_left]
      have had := c hV hA
      apply g.union (o _ had) ((o _ hV).inter (hD.isOpen o)) (b _ had) (ih hV)
      rw [← inter_assoc, inter_eq_self_of_subset_left inter_subset_left]
      exact ih had

lemma refine_compact (o : ∀ V, B V → IsOpen V)
    (basis : ∀ x ∈ S, ∀ W : Set X, IsOpen W → x ∈ W → ∃ V, B V ∧ x ∈ V ∧ V ⊆ W)
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (sub : K ⊆ S) (h : K ⊆ W) :
    ∃ V, Generated B V ∧ K ⊆ V ∧ V ⊆ W := by
  classical
  choose v hv using fun x : K => basis x (sub x.2) W hW (h x.2)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover v (fun x => o _ (hv x).1)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hv ⟨x,hx⟩).2.1⟩)
  refine ⟨_,?_,hF,iUnion₂_subset fun x _ => (hv x).2.2⟩
  clear hF
  induction F using Finset.induction_on with
  | empty => simp [Generated.empty]
  | insert a F _ ih => rw [Finset.set_biUnion_insert]; exact .insert (hv a).1 ih

lemma disjoint_inter (g : Gluing P) (f l : ℕ → Set X)
    (o : ∀ n, IsOpen (f n)) (o' : ∀ n, IsOpen (l n))
    (d : Pairwise (fun i j => Disjoint (f i) (f j)))
    (d' : Pairwise (fun i j => Disjoint (l i) (l j)))
    (p : ∀ i j, P (f i ∩ l j)) : P ((⋃ i, f i) ∩ (⋃ j, l j)) := by
  rw [iUnion_inter]
  apply g.disjoint _ (fun i => (o i).inter (isOpen_iUnion o'))
  · intro i
    rw [inter_iUnion]
    exact g.disjoint _ (fun j => (o i).inter (o' j)) (p i)
      (fun _ _ h => (d' h).mono inter_subset_right inter_subset_right)
  · exact fun _ _ h => (d h).mono inter_subset_left inter_subset_left

lemma annuli (g : Gluing P) (f : ℕ → Set X)
    (o : ∀ n, IsOpen (f n)) (b : ∀ n, P (f n)) (c : ∀ i j, P (f i ∩ f j))
    (d : ∀ i j : ℕ, i+2 ≤ j → Disjoint (f i) (f j)) :
    P (⋃ i, f i) := by
  have dd (r : ℕ) : Pairwise (fun i j => Disjoint (f (2*i+r)) (f (2*j+r))) := by
    intro i j h
    rcases lt_or_gt_of_ne h with ij | ji
    · exact d _ _ (by omega)
    · exact (d _ _ (by omega)).symm
  have e : (⋃ i, f i) = (⋃ i, f (2*i+0)) ∪ (⋃ i, f (2*i+1)) := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset
      (iUnion_subset fun _ => subset_iUnion _ _) (iUnion_subset fun _ => subset_iUnion _ _))
    rcases show i = 2*(i/2)+0 ∨ i = 2*(i/2)+1 by omega with h | h
    · exact (show f i ⊆ f (2*(i/2)+0) by rw [← h]).trans
        ((subset_iUnion (fun j => f (2*j+0)) (i/2)).trans subset_union_left)
    · exact (show f i ⊆ f (2*(i/2)+1) by rw [← h]).trans
        ((subset_iUnion (fun j => f (2*j+1)) (i/2)).trans subset_union_right)
  rw [e]
  exact g.union (isOpen_iUnion fun _ => o _) (isOpen_iUnion fun _ => o _)
    (g.disjoint _ (fun _ => o _) (fun _ => b _) (dd 0))
    (g.disjoint _ (fun _ => o _) (fun _ => b _) (dd 1))
    (g.disjoint_inter _ _ (fun _ => o _) (fun _ => o _) (dd 0) (dd 1) (fun _ _ => c _ _))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Gluing from an intersection-stable basis. -/
lemma cover (g : Gluing P) (hS : IsOpen S)
    (o : ∀ V, B V → IsOpen V)
    (c : ∀ {V W}, B V → B W → B (V ∩ W)) (b : ∀ V, B V → P V)
    (basis : ∀ x ∈ S, ∀ W : Set X, IsOpen W → x ∈ W → ∃ V, B V ∧ x ∈ V ∧ V ⊆ W) :
    P S := by
  classical
  have := hS.locallyCompactSpace
  let K₀ := CompactExhaustion.choice S
  let K := K₀.shiftr.shiftr
  let D (n : ℕ) := K (2*n+3) \ interior (K (2*n+1))
  let W (n : ℕ) := interior (K (2*n+4)) \ K (2*n)
  have comp (n) : IsCompact (D n) :=
    (K.isCompact _).diff isOpen_interior
  have op (n) : IsOpen (W n) :=
    isOpen_interior.sdiff (K.isCompact _).isClosed
  have incl (n) : D n ⊆ W n := fun _ hx =>
    ⟨K.subset_interior_succ _ hx.1,fun h => hx.2 (K.subset_interior_succ _ h)⟩
  choose f hf using fun n => refine_compact o basis
    ((comp n).image continuous_subtypeVal) (hS.isOpenMap_subtypeVal _ (op n))
    (image_subset_iff.mpr fun x _ => x.2) (image_mono (incl n))
  have union : S = ⋃ n, f n := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n =>
      (hf n).2.2.trans (image_subset_iff.mpr fun y _ => y.2))
    let y : S := ⟨x,hx⟩
    have e : K.find y = K₀.find y + 1 + 1 := by simp [K]
    let n := K₀.find y / 2
    refine mem_iUnion.mpr ⟨n,(hf n).2.1 ⟨y,⟨K.mem_iff_find_le.mpr ?_,?_⟩,rfl⟩⟩
    · unfold n; omega
    · intro h
      have := K.mem_iff_find_le.mp (interior_subset h)
      unfold n at this
      omega
  rw [union]
  refine g.annuli f (fun n => (hf n).1.isOpen o) (fun n => g.finite o c b (hf n).1)
    (fun i j => g.finite o c b ((hf i).1.inter c (hf j).1)) ?_
  intro i j hij
  apply Disjoint.mono (hf i).2.2 (hf j).2.2
  exact (disjoint_image_iff Subtype.val_injective).mpr (Set.disjoint_left.mpr
    fun _ hi hj => hj.2 (K.subset (show 2*i+4 ≤ 2*j by omega) (interior_subset hi.1)))

/-- Gluing from open neighborhoods on which the property holds hereditarily. -/
lemma of_local (g : Gluing P) (hS : IsOpen S)
    (h : ∀ x ∈ S, ∃ V, x ∈ interior V ∧ ∀ W, IsOpen W → W ⊆ V → P W) : P S := by
  apply g.cover (B := fun V => IsOpen V ∧ ∀ W, IsOpen W → W ⊆ V → P W) hS
    (fun _ h => h.1) (fun hv hw => ⟨hv.1.inter hw.1,
      fun _ o sub => hv.2 _ o (sub.trans inter_subset_left)⟩)
    (fun _ hv => hv.2 _ hv.1 Subset.rfl)
  intro x hx W hW hxW
  obtain ⟨V,hxV,hV⟩ := h x hx
  exact ⟨W ∩ interior V,⟨hW.inter isOpen_interior,
    fun _ ho sub => hV _ ho ((sub.trans inter_subset_right).trans interior_subset)⟩,
    ⟨hxW,hxV⟩,inter_subset_left⟩

end Gluing
end StackMHS.Betti.OpenPD
