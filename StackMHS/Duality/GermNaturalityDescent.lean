module

public import StackMHS.Duality.GermSumBranch

/-!
# Gluing cochains of germs along a surjective local homeomorphism

Two local representatives give the same germ downstairs if they agree
after restriction to a common lift. Thus the equalizer condition along
a presentation of the kernel pair suffices for gluing. Neither finite
fibres nor properness is needed.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum.Naturality

variable {V Y R : Type} [TopologicalSpace V] [TopologicalSpace Y] [TopologicalSpace R]
    (p : C(V,Y)) (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (a b : C(R,V)) (ha : IsLocalHomeomorph a) (he : p.comp a = p.comp b)
    (hk : ∀ x y, p x = p y → ∃ r, a r = x ∧ b r = y) {i : ℤ}

include hp hs in
theorem pull_injective (i : ℤ) : Function.Injective ((pull p).f i) := by
  intro c d h
  refine GermSum.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hs y
  rw [← branch_pull p hp x rfl c, h, branch_pull]

include hp ha he hk in
theorem descend_unique {c : (cochains V).E i} (hc : (pull a).f i c = (pull b).f i c)
    {x y : V} (e : p x = p y) {d f : (cochains Y).E i}
    (hx : (eval x).f i ((pull p).f i d) = (eval x).f i c)
    (hy : (eval y).f i ((pull p).f i f) = (eval y).f i c) :
    (eval (p x)).f i d = (eval (p x)).f i f := by
  obtain ⟨r, rfl, rfl⟩ := hk x y e
  apply (stalkPull_bijective (p.comp a) (hp.comp ha) r).1
  rw [← eval_pull, ← eval_pull]
  calc
    _ = (eval r).f i ((pull a).f i c) := by
      rw [pull_comp_apply, eval_pull, hx, eval_pull]
    _ = (eval r).f i ((pull b).f i c) := by rw [hc]
    _ = _ := by rw [he, pull_comp_apply, eval_pull, eval_pull, hy]

variable [MetrizableSpace Y]
include hp hs ha he hk

theorem exists_descend {c : (cochains V).E i} (hc : (pull a).f i c = (pull b).f i c) :
    ∃ d, (pull p).f i d = c := by
  choose u hu using fun y => hs y
  choose d hd using fun x => exists_pull p hp x c
  let g (y : Y) := (eval y).f i (d (u y))
  have h (x : V) {f : (cochains Y).E i} (hx : (eval x).f i ((pull p).f i f) = (eval x).f i c) :
      (eval (p x)).f i f = g (p x) :=
    descend_unique p hp a b ha he hk hc (hu (p x)).symm hx (hd (u (p x))).self_of_nhds
  have loc (y : Y) : ∃ f : (cochains Y).E i, ∀ᶠ z in 𝓝 y, (eval z).f i f = g z := by
    obtain ⟨x,rfl⟩ := hs y
    refine ⟨d x, ?_⟩
    have H := hp.isOpenMap.image_mem_nhds (hd x)
    exact Filter.Eventually.mono H fun _ ⟨z,hz,e⟩ => e ▸ h z hz
  obtain ⟨f,hf⟩ := exists_of_local g loc
  refine ⟨f, GermSum.ext fun x => ?_⟩
  rw [eval_pull, hf, ← h x (hd x).self_of_nhds, ← eval_pull]
  exact (hd x).self_of_nhds

variable {Z : Cx.{0}} (c : Z ⟶ₖ cochains V)
    (hc : ∀ i x, (pull a).f i (c.f i x) = (pull b).f i (c.f i x))

def descend : Z ⟶ₖ cochains Y where
  f i :=
    { toFun := fun x => (exists_descend p hp hs a b ha he hk (hc i x)).choose
      map_zero' := by
        apply pull_injective p hp hs
        exact (exists_descend p hp hs a b ha he hk (hc i 0)).choose_spec.trans
          ((map_zero _).trans (map_zero _).symm)
      map_add' x y := by
        apply pull_injective p hp hs
        rw [map_add ((pull p).f i)]
        exact (exists_descend p hp hs a b ha he hk (hc i (x+y))).choose_spec.trans
          ((map_add _ _ _).trans (congrArg₂ (· + ·)
            (exists_descend p hp hs a b ha he hk (hc i x)).choose_spec.symm
            (exists_descend p hp hs a b ha he hk (hc i y)).choose_spec.symm)) }
  comm := by
    intro i j e x
    apply pull_injective p hp hs
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact ((pull p).comm e _).symm.trans
      ((congrArg ((cochains V).d e) (exists_descend p hp hs a b ha he hk (hc i x)).choose_spec).trans
        ((c.comm e x).trans (exists_descend p hp hs a b ha he hk (hc j _)).choose_spec.symm))

include hc in
theorem pull_descend (i : ℤ) (x : Z.E i) :
    (pull p).f i ((descend p hp hs a b ha he hk c hc).f i x) = c.f i x :=
  (exists_descend p hp hs a b ha he hk (hc i x)).choose_spec

end StackMHS.Betti.GermSum.Naturality
