module

public import StackMHS.Duality.OpenPD
public import StackMHS.Duality.GermSliceCompact

/-!
# Intrinsic compact supports and the compactified model

Restriction to an open embedding identifies the zone complex supported in its
image with the intrinsic complex of compactly supported germs. The inverse is
extension by zero, given by the covariant sum over the open embedding.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp

namespace StackMHS.Betti.OpenPD

open Cx GermSum GermSum.Slice

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S T : Set X} {i k n : ℤ}

/-- Forget the support condition. -/
abbrev forget (S : Set X) : cx ℚ (supp S) ⟶ₖ cochains X :=
  relax (show supp S ≤ (1 : Zone X) from (supp S).le_ord)

lemma support_forget (c : (cx ℚ (supp S)).E i) : support ((forget S).f i c) ⊆ S := by
  intro x
  contrapose
  intro hx
  rw [GermSum.notMem_support,GermSum.eval,forget,at_relax]
  exact atPt_bd (r := supp S) hx c

lemma exists_forget (c : (cochains X).E i) (h : support c ⊆ S) :
    ∃ u, (forget S).f i u = c := by
  obtain ⟨a,ha,rfl⟩ := elt_surj c
  have v : Van (supp S).bd a := fun x hx => by_contra fun he => hx (h (a := x) he)
  exact ⟨elt _ a v,relax_elt _ _⟩

lemma forget_injective (S : Set X) (i : ℤ) : Injective ((forget S).f i) :=
  relax_inj _ subset_union_left

lemma forget_incl (h : S ⊆ T) (c : (cx ℚ (supp S)).E i) :
    (forget T).f i ((incl h).f i c) = (forget S).f i c :=
  congrArg (fun t => t.f i c) (relax_comp (supp_mono h) (show supp T ≤ (1 : Zone X)
    from (supp T).le_ord))

variable (f : C(Y,X)) (hf : IsOpenEmbedding f)

section

variable [T2Space Y] [MetrizableSpace X]

theorem pull_compactPush (c : (compact Y).E i) :
    (pull f).f i ((val X).f i ((compactPush f hf.isLocalHomeomorph).f i c)) =
      (val Y).f i c := by
  apply GermSum.ext
  intro y
  let a := (val Y).f i c
  obtain ⟨b,hb⟩ := GermSum.exists_pull f hf.isLocalHomeomorph y a
  have e := eval_push_eq_sum f hf.isLocalHomeomorph a
    (properSupport_of_compact _ (compact_val c)) (f y) (fun _ : Unit => y) (fun _ => rfl)
    (injective_of_subsingleton _) (fun _ he _ => ⟨(),(hf.injective he).symm⟩) (fun _ => b)
    (fun _ => hb.self_of_nhds)
  rw [Fintype.sum_unique] at e
  rw [GermSum.eval_pull]
  exact (congrArg _ e).trans ((GermSum.eval_pull f b y).symm.trans hb.self_of_nhds)

theorem compactPush_injective (i : ℤ) :
    Injective ((compactPush f hf.isLocalHomeomorph).f i) := by
  intro c d e
  apply (compactSupport Y).val_ext
  change (val Y).f i c = (val Y).f i d
  rw [← pull_compactPush f hf c,← pull_compactPush f hf d,e]

end

variable (hr : range f = S)

def ordRead (hf : IsOpenEmbedding f) (hr : range f = S) :
    cx ℚ (ord S) ⟶ₖ cochains Y :=
  pullZ f (pre_to_one (Models.of_open f hf hr).mem)

lemma qiso_ordRead (hr : range f = S) : (ordRead f hf hr).Qiso :=
  (Models.of_open f hf hr).qiso

section

variable [CompactSpace X]

/-- Read supported germs on the open itself, retaining compact support. -/
def compactRead (hf : IsOpenEmbedding f) (hr : range f = S) :
    cx ℚ (supp S) ⟶ₖ compact Y :=
  (compactSupport Y).lift ((pull f).comp (forget S)) (by
    intro i c
    change IsCompact (support ((pull f).f i ((forget S).f i c)))
    rw [support_pull_eq _ hf.isLocalHomeomorph,hf.isInducing.isCompact_iff,
      image_preimage_eq_of_subset ((support_forget c).trans hr.ge)]
    exact (isClosed_support _).isCompact)

lemma val_compactRead (c : (cx ℚ (supp S)).E i) :
    (val Y).f i ((compactRead f hf hr).f i c) =
      (pull f).f i ((forget S).f i c) := rfl

lemma read_injective (i : ℤ) : Injective ((compactRead f hf hr).f i) := by
  rw [injective_iff_map_eq_zero]
  intro c e
  apply forget_injective S i
  apply GermSum.ext
  intro x
  rw [map_zero,map_zero]
  by_cases h : x ∈ S
  · obtain ⟨y,rfl⟩ := hr.ge h
    apply (stalkPull_bijective f hf.isLocalHomeomorph y).injective
    rw [← GermSum.eval_pull, ← val_compactRead f hf hr,e,map_zero,map_zero,map_zero]
  · exact (GermSum.notMem_support _ _).mp fun he => h (support_forget c he)

lemma read_cup :
    (cupZ ℚ (mul_le (Subset.rfl (s := S)))).Maps (compactCup Y) (ordRead f hf hr)
      (compactRead f hf hr) (compactRead f hf hr) := by
  intro i k n e x y
  apply (compactSupport Y).val_ext
  let h : pre f (supp S) ≤ 1 := pre_to_one (fun _ => trivial)
  have m := cupZ_pull (R := ℚ) (mul_le (Subset.rfl (s := S))) (one_mul_le 1)
    f (pre_to_one (Models.of_open f hf hr).mem) h h
  have r : (pull f).comp (forget S) = pullZ f h := pullZ_relax _ _ _
  change ((pull f).comp (forget S)).f n _ = (product Y).f e _ (((pull f).comp (forget S)).f k y)
  rw [r]
  exact m e x y

variable [T2Space Y] [MetrizableSpace X]

lemma read_surjective (i : ℤ) : Surjective ((compactRead f hf hr).f i) := by
  intro c
  let a := (val X).f i ((compactPush f hf.isLocalHomeomorph).f i c)
  have ha : support a ⊆ S :=
    (support_push f hf.isLocalHomeomorph _ (properSupport_of_compact f (compact_val c))).trans
      ((image_subset_range ..).trans hr.le)
  obtain ⟨b,hb⟩ := exists_forget a ha
  refine ⟨b,(compactSupport Y).val_ext ?_⟩
  change (val Y).f i ((compactRead f hf hr).f i b) = (val Y).f i c
  rw [val_compactRead,hb]
  exact pull_compactPush f hf c

theorem qiso_compactRead : (compactRead f hf hr).Qiso :=
  Hom.qiso_of_bijective _ fun i => ⟨read_injective f hf hr i,read_surjective f hf hr i⟩

theorem compactPush_read (c : (cx ℚ (supp S)).E i) :
    (val X).f i ((compactPush f hf.isLocalHomeomorph).f i ((compactRead f hf hr).f i c)) =
      (forget S).f i c := by
  let a := (compactRead f hf hr).f i c
  let u := (val X).f i ((compactPush f hf.isLocalHomeomorph).f i a)
  have ha : support u ⊆ S :=
    (support_push f hf.isLocalHomeomorph _ (properSupport_of_compact f (compact_val a))).trans
      ((image_subset_range ..).trans hr.le)
  obtain ⟨b,hb⟩ := exists_forget u ha
  have eq : b = c := by
    apply read_injective f hf hr i
    apply (compactSupport Y).val_ext
    change (val Y).f i ((compactRead f hf hr).f i b) = (val Y).f i ((compactRead f hf hr).f i c)
    rw [val_compactRead,hb]
    exact pull_compactPush f hf a
  exact hb.symm.trans (congrArg _ eq)

theorem compactRead_natural [MetrizableSpace Z] (g : C(Z,X))
    (hg : IsOpenEmbedding g) (ht : range g = T)
    (u : C(Y,Z)) (hu : IsOpenEmbedding u) (e : g.comp u = f) (h : S ⊆ T) :
    (compactPush u hu.isLocalHomeomorph).comp (compactRead f hf hr) =
      (compactRead g hg ht).comp (incl h) := by
  subst f
  apply Hom.ext
  intro i c
  apply compactPush_injective g hg i
  apply (compactSupport X).val_ext
  change (val X).f i (((compactPush g hg.isLocalHomeomorph).comp
    (compactPush u hu.isLocalHomeomorph)).f i _) =
      (val X).f i ((compactPush g hg.isLocalHomeomorph).f i
        ((compactRead g hg ht).f i ((incl h).f i c)))
  rw [← compactPush_comp,compactPush_read,compactPush_read,forget_incl]

end
end StackMHS.Betti.OpenPD
