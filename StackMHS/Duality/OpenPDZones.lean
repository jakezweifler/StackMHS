/-
The support short exact sequence adapts Supp.mv from OpenAI, openai/math,
Apache License 2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Betti/ZoneCosheaf.lean.
The proof here retains termwise exactness for dualizing this sequence.
-/
module

public import StackMHS.Duality.OpenPDMV
public import StackMHS.Betti.Singular.ZoneCosheaf

/-!
# Ordinary and supported germs on opens

The ordinary complex is a sheaf with surjective restriction maps.
The supported complex is a cosheaf with injective structure maps,
when the ambient space is compact. We need exactness in each degree.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp

namespace StackMHS.Betti.OpenPD

open Cx

variable {X : Type} [TopologicalSpace X] {S T : Set X}
  {A : Type} [AddCommGroup A] {i : ℤ} {I : Type}

abbrev res (h : S ⊆ T) : cx A (ord T) ⟶ₖ cx A (ord S) := relax (ord_le_ord h)

lemma res_at (h : S ⊆ T) {x : X} (hx : x ∈ S) (u : (cx A (ord T)).E i) :
    (atPt (r := ord S) hx).f i ((res h).f i u) = (atPt (r := ord T) (h hx)).f i u :=
  at_relax _ _ _

lemma incl_at (h : S ⊆ T) (x : X) (u : (cx A (supp S)).E i) :
    (atPt (r := supp T) (x := x) trivial).f i ((incl h).f i u) =
      (atPt (r := supp S) (x := x) trivial).f i u := at_relax _ _ _

section Metrizable

variable [MetrizableSpace X] (A)

lemma ord_shortExact (o : IsOpen S) (p : IsOpen T) :
    ShortExact
      (prod.lift (res (A := A) (show S ⊆ S ∪ T from subset_union_left)) (res subset_union_right))
      (MV.diff (res (show S ∩ T ⊆ S from inter_subset_left)) (res inter_subset_right)) where
  inj i a b e := by
    apply at_ext
    intro x hx
    rcases (show x ∈ S ∪ T from hx) with hs | ht
    · rw [← res_at subset_union_left hs, ← res_at subset_union_left hs]
      exact congrArg _ (congrArg prod.fst e)
    · rw [← res_at subset_union_right ht, ← res_at subset_union_right ht]
      exact congrArg _ (congrArg prod.snd e)
  exact i z := by
    rw [MV.diff_f,sub_eq_zero]
    constructor
    · obtain ⟨a,ha,ea⟩ := elt_surj (prod.fst z)
      obtain ⟨b,hb,eb⟩ := elt_surj (prod.snd z)
      rw [← ea,← eb,res,res,relax_elt,relax_elt,elt_eq]
      intro e
      obtain ⟨c,hc,hc'⟩ := glue (.inl ⟨o,p⟩) e
      refine ⟨elt _ c (show Van (ord (S ∪ T)).bd c from Van.empty), prod.ext ?_ ?_⟩
      · rw [prod.lift_f_apply,prod.fst_mk,← ea,res,relax_elt,elt_eq]
        exact hc
      · rw [prod.lift_f_apply,prod.snd_mk,← eb,res,relax_elt,elt_eq]
        exact hc'
    · rintro ⟨x,rfl⟩
      obtain ⟨a,ha,rfl⟩ := elt_surj x
      simp only [prod.lift_f_apply,prod.fst_mk,prod.snd_mk,res,relax_elt]
  surj i z := by
    obtain ⟨x,hx⟩ := relax_surj (ord_le_ord inter_subset_left) Subset.rfl z
    refine ⟨prod.mk x 0, ?_⟩
    rw [MV.diff_f,prod.fst_mk,prod.snd_mk,map_zero,sub_zero]
    exact hx

lemma supp_shortExact (o : IsOpen S) (p : IsOpen T) :
    ShortExact
      (prod.lift (incl (A := A) (show S ∩ T ⊆ S from inter_subset_left)) (incl inter_subset_right))
      (MV.diff (incl (show S ⊆ S ∪ T from subset_union_left)) (incl subset_union_right)) where
  inj _ _ _ e := inj inter_subset_left (congrArg prod.fst e)
  exact i z := by
    rw [MV.diff_f,sub_eq_zero]
    constructor
    · obtain ⟨a,ha,ea⟩ := elt_surj (prod.fst z)
      obtain ⟨b,hb,eb⟩ := elt_surj (prod.snd z)
      rw [← ea,← eb,incl_elt,incl_elt,elt_eq]
      intro e
      have van : Van (supp (S ∩ T)).bd a := by
        intro x hx
        by_cases hx' : x ∈ S
        · exact (e x trivial).trans (hb x (fun m => hx ⟨hx',m⟩))
        · exact ha x hx'
      refine ⟨elt _ _ van, prod.ext ?_ ?_⟩
      · exact (incl_elt inter_subset_left van).trans ea
      · exact (incl_elt inter_subset_right van).trans (((elt_eq _ hb).mpr e).trans eb)
    · rintro ⟨u,rfl⟩
      exact (incl_comp inter_subset_left subset_union_left u).trans
        (incl_comp inter_subset_right subset_union_right u).symm
  surj i z := by
    obtain ⟨a,ha,rfl⟩ := elt_surj z
    have ha' : Van (Tᶜ ∩ Sᶜ) a := ha.mono fun _ hx hz => hz.elim hx.2 hx.1
    obtain ⟨b,hb,e⟩ := glue_zero (.inr ⟨p.isClosed_compl,o.isClosed_compl⟩) ha'
    have hba : Van Tᶜ (b-a) := by
      intro x hx
      rw [map_sub,e x hx,sub_self]
    refine ⟨prod.mk (elt _ _ hb) (elt _ _ hba),?_⟩
    rw [MV.diff_f,prod.fst_mk,prod.snd_mk]
    have el := incl_elt (T := S ∪ T) subset_union_left hb
    have er := incl_elt (T := S ∪ T) subset_union_right hba
    refine (congrArg₂ (fun x y => x - y) el er).trans ((sub_elt _ _).trans ?_)
    exact (elt_eq _ ha).mpr (fun x _ => congrArg ((germ x).f i) (sub_sub_cancel b a))

lemma ord_disjoint_bijective (V : I → Set X) (o : ∀ j, IsOpen (V j))
    (d : Pairwise (fun i j => Disjoint (V i) (V j))) (i : ℤ) :
    Bijective ((pi.lift fun j => res (A := A) (subset_iUnion V j)).f i) := by
  classical
  constructor
  · intro a b e
    apply at_ext
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, V j from hx)
    rw [← res_at (subset_iUnion V j) hj, ← res_at (subset_iUnion V j) hj]
    exact congrArg _ (congrArg (pi.eval j) e)
  · intro z
    choose a ha ea using fun j => elt_surj (r := ord (V j)) (pi.eval j z)
    let J (x : X) := ∃ j, x ∈ V j
    let s (x : X) := if h : J x then (germ x).f i (a h.choose) else 0
    have hs (x : X) (j : I) (hx : x ∈ V j) : s x = (germ x).f i (a j) := by
      have h : J x := ⟨j,hx⟩
      have e : h.choose = j :=
        by_contra fun ne => Set.disjoint_left.mp (d ne) h.choose_spec hx
      rw [show s x = _ from dite_eq_left h,e]
    obtain ⟨u,hu⟩ := patch (U := ⋃ j, V j) (.id X) .id s (by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      refine ⟨a j,?_⟩
      filter_upwards [(o j).mem_nhds hj] with y hy
      exact fun _ => (hs y j hy).symm)
    refine ⟨elt _ u (show Van (ord (⋃ j, V j)).bd u from Van.empty),pi.ext fun j => ?_⟩
    rw [pi.eval_lift, ← ea j, res, relax_elt, elt_eq]
    exact fun x hx => (hu x (mem_iUnion.mpr ⟨j,hx⟩)).trans (hs x j hx)

lemma ord_disjoint (V : I → Set X) (o : ∀ j, IsOpen (V j))
    (d : Pairwise (fun i j => Disjoint (V i) (V j))) :
    (pi.lift fun j => res (A := A) (subset_iUnion V j)).Qiso :=
  Hom.qiso_of_bijective _ (ord_disjoint_bijective A V o d)

end Metrizable

lemma supp_disjoint_injective (V : I → Set X)
    (d : Pairwise (fun i j => Disjoint (V i) (V j))) (i : ℤ) :
    Injective ((sum.desc fun j => incl (A := A) (subset_iUnion V j)).f i) := by
  classical
  let f := sum.desc fun j => incl (A := A) (subset_iUnion V j)
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply sum.ext
  intro j
  rw [map_zero]
  apply eq_zero_of_at
  intro x _
  by_cases h : x ∈ V j
  · suffices e : (atPt (r := supp (⋃ j, V j)) (x := x) trivial).f i (f.f i z) =
        (atPt (r := supp (V j)) (x := x) trivial).f i ((sum.π _ j).f i z) by
      rw [show f.f i z = 0 from hz,map_zero] at e
      exact e.symm
    clear hz
    induction z using sum.induction with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]
    | incl k y =>
      simp only [f,sum.desc_ι_f,incl_at]
      by_cases e : j = k
      · subst k; rw [sum.π_ι_f]
      · rw [sum.π_ι_f_ne e,map_zero]
        exact atPt_bd (r := supp (V k)) (fun hk => Set.disjoint_left.mp (d e) h hk) y
  · exact atPt_bd (r := supp (V j)) h _

lemma supp_disjoint_surjective [MetrizableSpace X] [CompactSpace X]
    (V : I → Set X) (o : ∀ j, IsOpen (V j)) (i : ℤ) :
    Surjective ((sum.desc fun j => incl (A := A) (subset_iUnion V j)).f i) := by
  classical
  let W (F : Finset I) := ⋃ j ∈ F, V j
  have op (F) : IsOpen (W F) := isOpen_iUnion fun j => isOpen_iUnion fun _ => o j
  have sub (F) : W F ⊆ ⋃ j, V j := iUnion₂_subset fun j _ => subset_iUnion _ j
  have c := colim A (G := W) (fun _ _ h => biUnion_mono h fun _ _ => Subset.rfl)
    sub (fun _ h hk => h.elim_finite_subcover V o hk)
  let f := sum.desc fun j => incl (A := A) (subset_iUnion V j)
  have finite (F : Finset I) (u : (cx A (supp (W F))).E i) :
      ∃ z, f.f i z = (incl (sub F)).f i u := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      rw [map_zero]
      have hu : u = 0 := eq_zero_of_at fun x _ => atPt_bd (r := supp (W ∅))
        (show x ∉ W ∅ by simp [W]) _
      rw [hu,map_zero]
    | insert j F _ ih =>
      have e : W (insert j F) = V j ∪ W F := Finset.set_biUnion_insert ..
      have step (h : V j ∪ W F ⊆ ⋃ j, V j)
          (v : (cx A (supp (V j ∪ W F))).E i) : ∃ z, f.f i z = (incl h).f i v := by
        obtain ⟨w,rfl⟩ := (supp_shortExact A (o j) (op F)).surj i v
        obtain ⟨y,hy⟩ := ih (prod.snd w)
        refine ⟨(sum.ι _ j).f i (prod.fst w) - y,?_⟩
        rw [map_sub,hy,MV.diff_f,map_sub,incl_comp,incl_comp]
        exact congrArg (fun x => x - _) (sum.desc_ι_f _ _)
      have change_set (W' : Set X) (subW : W' ⊆ ⋃ j, V j) (ew : W' = V j ∪ W F)
          (v : (cx A (supp W')).E i) : ∃ z, f.f i z = (incl subW).f i v := by
        subst W'
        exact step subW v
      exact change_set _ _ e u
  intro z
  obtain ⟨F,u,rfl⟩ := (c i).surj z
  exact finite F u

lemma supp_disjoint (A : Type) [AddCommGroup A] [MetrizableSpace X] [CompactSpace X]
    (V : I → Set X) (o : ∀ j, IsOpen (V j))
    (d : Pairwise (fun i j => Disjoint (V i) (V j))) :
    (sum.desc fun j => incl (A := A) (subset_iUnion V j)).Qiso :=
  Hom.qiso_of_bijective _ fun i => ⟨supp_disjoint_injective V d i,supp_disjoint_surjective V o i⟩

end StackMHS.Betti.OpenPD
