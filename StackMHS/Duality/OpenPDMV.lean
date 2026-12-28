module

public import StackMHS.Duality.OpenPDDual
public import StackMHS.Hodge.Cx.Cart
public import StackMHS.Hodge.Cx.Sum

/-!
# Gluing cochain duality

An ordinary restriction diagram maps to the shifted dual of a compact-support
diagram. The two Mayer–Vietoris sequences use the same difference convention,
so the comparison on their middle terms carries a minus sign on its second
component. Disjoint unions are handled by the dual of a direct sum.
-/

@[expose] public section
noncomputable section

open Function Module
universe u v

namespace OAI.NumberTheory.Transcendence.Cx.dual

variable {K : Type} [Field K] {n i : ℤ}

section Binary

variable {A B C D : Cx.{u}} {W X Y Z : Cx.{v}}
  [W.Scalar K] [X.Scalar K] [Y.Scalar K] [Z.Scalar K]

/-- Pair of functionals with the second sign reversed. -/
def difference (X Y : Cx.{v}) (K : Type) [Field K] [X.Scalar K] [Y.Scalar K] (n : ℤ) :
    (X.dual K n).prod (Y.dual K n) ⟶ₖ (X.prod Y).dual K n :=
  (map n _ prod.linear_π₁).comp (prod.π₁ _ _) -
    (map n _ prod.linear_π₂).comp (prod.π₂ _ _)

lemma difference_apply (a : ((X.dual K n).prod (Y.dual K n)).E i)
    (x : (X.prod Y).E (n-i)) :
    ev ((difference X Y K n).f i a) x =
      ev (prod.fst a) (prod.fst x) - ev (prod.snd a) (prod.snd x) := rfl

lemma qiso_difference (X Y : Cx.{v}) (K : Type) [Field K] [X.Scalar K] [Y.Scalar K] (n : ℤ) :
    (difference X Y K n).Qiso := by
  apply Hom.qiso_of_bijective
  intro i
  constructor
  · intro a b e
    have eq (x) := DFunLike.congr_fun (congrArg ev e) x
    apply prod.ext
    · apply LinearMap.ext
      intro x
      simpa only [difference_apply,prod.fst_mk,prod.snd_mk,map_zero,sub_zero] using
        eq (prod.mk x 0)
    · apply LinearMap.ext
      intro y
      simpa only [difference_apply,prod.fst_mk,prod.snd_mk,map_zero,zero_sub,neg_inj] using
        eq (prod.mk 0 y)
  · intro φ
    refine ⟨prod.mk ((map n _ prod.linear_inl).f i φ) (-((map n _ prod.linear_inr).f i φ)),?_⟩
    apply LinearMap.ext
    intro z
    change ev φ (prod.mk (prod.fst z) 0) - -ev φ (prod.mk 0 (prod.snd z)) = ev φ z
    rw [sub_neg_eq_add, ← map_add]
    exact congrArg _ (prod.ext (by simp) (by simp))

lemma qiso_prod {a : A ⟶ₖ X} {b : B ⟶ₖ Y}
    (ha : a.Qiso) (hb : b.Qiso) : (prod.map a b).Qiso := by
  intro i
  have e : (prod.HEquiv _ _ i) ∘ (prod.map a b).H i =
      Prod.map (a.H i) (b.H i) ∘ (prod.HEquiv _ _ i) := by
    funext z
    obtain ⟨z,hz,rfl⟩ := cl_surj z
    rw [comp_apply,comp_apply, Hom.H_cl _ hz,prod.HEquiv_apply,prod.HEquiv_apply]
    simp [hz]
  rw [← (prod.HEquiv _ _ i).bijective.of_comp_iff',e]
  exact ((ha i).prodMap (hb i)).comp (prod.HEquiv _ _ i).bijective

/-- Mayer–Vietoris step for ordinary cochains and compact supports. Here
`A, B, C, D` are the union, two opens and intersection, in that order,
and `W, X, Y, Z` are the compact-support complexes in the same order. -/
lemma qiso_union
    {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    {t' : X ⟶ₖ W} {l' : Y ⟶ₖ W} {r' : Z ⟶ₖ X} {b' : Z ⟶ₖ Y}
    (so : ShortExact (prod.lift t l) (MV.diff r b))
    (ss : ShortExact (prod.lift r' b') (MV.diff t' l'))
    (ht : t'.Linear K) (hl : l'.Linear K) (hr : r'.Linear K) (hb : b'.Linear K)
    {a : A ⟶ₖ W.dual K n} {f : B ⟶ₖ X.dual K n}
    {g : C ⟶ₖ Y.dual K n} {d : D ⟶ₖ Z.dual K n}
    (T : (map n t' ht).comp a = f.comp t) (L : (map n l' hl).comp a = g.comp l)
    (R : (map n r' hr).comp f = d.comp r) (B' : (map n b' hb).comp g = d.comp b)
    (hf : f.Qiso) (hg : g.Qiso) (hd : d.Qiso) : a.Qiso := by
  let m := (difference X Y K n).comp (prod.map f g)
  have e := shortExact n ss (prod.linear_lift hr hb) (MV.linear_diff ht hl)
  refine (so.maps e a m d ?_ ?_).left ((qiso_difference X Y K n).comp (qiso_prod hf hg)) hd
  · apply Hom.ext
    intro i u
    apply LinearMap.ext
    intro z
    change ev (a.f i u) (t'.f _ (prod.fst z) - l'.f _ (prod.snd z)) =
      ev ((f.comp t).f i u) (prod.fst z) - ev ((g.comp l).f i u) (prod.snd z)
    rw [map_sub, ← T, ← L]
    rfl
  · apply Hom.ext
    intro i u
    apply LinearMap.ext
    intro z
    change ev (((map n r' hr).comp f).f i (prod.fst u)) z -
      ev (((map n b' hb).comp g).f i (prod.snd u)) z =
      ev (d.f i (r.f _ (prod.fst u) - b.f _ (prod.snd u))) z
    rw [R,B',map_sub]
    rfl

end Binary

section Family

variable {I : Type} {A : Cx.{u}} {W : Cx.{v}} [W.Scalar K]
  {B : I → Cx.{u}} {X : I → Cx.{v}} [∀ a, (X a).Scalar K]

/-- Restriction of a functional on the direct sum to each summand. -/
def split (X : I → Cx.{v}) (K : Type) [Field K] [∀ a, (X a).Scalar K] (n : ℤ) :
    (sum X).dual K n ⟶ₖ pi (fun a => (X a).dual K n) :=
  pi.lift fun j => map n (sum.ι X j) sum.linear_ι

lemma qiso_split (X : I → Cx.{v}) (K : Type) [Field K] [∀ a, (X a).Scalar K] (n : ℤ) :
    (split X K n).Qiso := by
  classical
  apply Hom.qiso_of_bijective
  intro i
  constructor
  · intro φ ψ h
    apply LinearMap.ext
    intro x
    change ev φ x = ev ψ x
    induction x using sum.induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | incl j y =>
      exact DFunLike.congr_fun (congrArg (fun z => ev (pi.eval j z)) h) y
  · intro φ
    let p (j : I) := ev (pi.eval j φ)
    let f := sum.extend (X := X) (i := n-i) fun j => (p j).toAddMonoidHom
    have smul (r : K) (x : (sum X).E (n-i)) : f (r • x) = r • f x := by
      induction x using sum.induction with
      | zero => simp
      | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
      | incl j y =>
        rw [← sum.linear_ι.map_smul]
        simp [f]
    refine ⟨(⟨f,smul⟩ : Dual K ((sum X).E (n-i))),?_⟩
    apply pi.ext
    intro j
    apply LinearMap.ext
    intro x
    exact sum.extend_ι (X := X) (fun j => (p j).toAddMonoidHom) x

/-- Disjoint union step. Ordinary cochains split as a product and compactly
supported cochains as a sum. -/
lemma qiso_iUnion (t : ∀ j, A ⟶ₖ B j) (s : ∀ j, X j ⟶ₖ W) (hs : ∀ j, (s j).Linear K)
    (ho : (pi.lift t).Qiso) (hc : (sum.desc s).Qiso)
    {a : A ⟶ₖ W.dual K n} {f : ∀ j, B j ⟶ₖ (X j).dual K n}
    (nat : ∀ j, (map n (s j) (hs j)).comp a = (f j).comp (t j))
    (hf : ∀ j, (f j).Qiso) : a.Qiso := by
  have lin : (sum.desc s).Linear K :=
    sum.linear_iff.mpr fun j => by rw [sum.desc_ι]; exact hs j
  apply (qiso n _ lin hc).cancel_left
  apply (qiso_split X K n).cancel_left
  convert (pi.qiso_map hf).comp ho using 1
  apply Hom.ext
  intro i u
  apply pi.ext
  intro j
  apply LinearMap.ext
  intro y
  change ev (a.f i u) ((sum.desc s).f _ ((sum.ι X j).f _ y)) =
    ev (((f j).comp (t j)).f i u) y
  rw [sum.desc_ι_f, ← nat]
  rfl

end Family
end OAI.NumberTheory.Transcendence.Cx.dual
