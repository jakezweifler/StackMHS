module

public import StackMHS.Duality.OpenPDPoint

/-!
# Independence of compactification and analytic chart

The trace is characterized by the classes of points, using only the complex
orientation of the source. It commutes with extension by zero, including
between two different compactifications.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

open Cx GermSum GermSum.Slice

variable {X D U X' D' U' Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace X'] [TopologicalSpace D'] [TopologicalSpace U']
  [TopologicalSpace Y] [TopologicalSpace Z] [Plots U] [Plots U'] [Plots Y]
  {b : C(D, X)} {j : C(U, X)} {b' : C(D', X')} {j' : C(U', X')} {d : ℕ}
  (p : CompactPair b j d) (f : C(Y,U)) (hf : IsOpenEmbedding f)
  (q : CompactPair b' j' d)

/-- The trace does not depend on the chosen ambient analytic charts. -/
theorem compactTrace_eq (g : C(Y,U')) (hg : IsOpenEmbedding g)
    (af : ∀ y, HolIsoAt f y) (ag : ∀ y, HolIsoAt g y) :
    compactTrace p f hf = compactTrace q g hg := by
  have := (p.regular_open.of_isOpenEmbedding hf).t2
  exact compactTrace_ext p f hf af fun y =>
    (compactTrace_point p f hf y (af y)).trans (compactTrace_point q g hg y (ag y)).symm

variable [Plots Z] [T2Space Y] [MetrizableSpace Z] (g : C(Z,U')) (hg : IsOpenEmbedding g)
    (af : ∀ y, HolIsoAt f y) (ag : ∀ z, HolIsoAt g z)

include af ag in
/-- Covariance of integration along an open embedding between arbitrary manifold opens. -/
theorem compactTrace_push (u : C(Y,Z)) (hu : IsOpenEmbedding u)
    (au : ∀ y, HolIsoAt u y) (x : (compact Y).H (2*d)) :
    compactTrace q g hg ((compactPush u hu.isLocalHomeomorph).H _ x) =
      compactTrace p f hf x := by
  rw [compactTrace_natural q (g.comp u) (hg.comp hu) g hg u hu rfl,
    compactTrace_eq p f hf q (g.comp u) (hg.comp hu) af
      (fun y => (ag (u y)).comp (f := u) (au y))]

include q hg in
/-- Restriction of a point class to an open neighborhood and extension back. -/
theorem compactPush_point (u : C(Y,Z)) (hu : IsOpenEmbedding u)
    (y : Y) (ay : HolIsoAt u y) (az : HolIsoAt g (u y)) :
    (compactPush u hu.isLocalHomeomorph).H _ (compactPoint d y) =
      compactPoint d (u y) := by
  have := q.compact
  have := q.regular.metrizable
  let v := g.comp u
  have hv := hg.comp hu
  have av : HolIsoAt v y := az.comp (f := u) ay
  have h : range (j'.comp v) ⊆ range (j'.comp g) := range_comp_subset (j'.comp g) u
  have nat := compactRead_natural (j'.comp v) (q.openEmbedding.comp hv) rfl
    (j'.comp g) (q.openEmbedding.comp hg) rfl u hu rfl h
  rw [← supportEquiv_gen q v hv y av,← supportEquiv_gen q g hg (u y) az,
    supportEquiv_apply,supportEquiv_apply,← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,
    nat,Cx.Hom.comp_H,AddMonoidHom.comp_apply]
  exact congrArg _ (Seeds.send_gen _ _ _ h)

include p hf q hg af ag in
/-- A point pushes forward to its image under a local analytic isomorphism,
without a properness hypothesis on the map. -/
theorem compactPush_point_local (u : C(Y,Z)) (hu : IsLocalHomeomorph u)
    (au : ∀ y, HolIsoAt u y) (y : Y) :
    (compactPush u hu).H _ (compactPoint d y) = compactPoint d (u y) := by
  have := (p.regular_open.of_isOpenEmbedding hf).metrizable
  obtain ⟨V,hV,hy,inj⟩ := hu.isLocallyInjective y
  let v := subVal V
  have hv : IsOpenEmbedding v := hV.isOpenEmbedding_subtypeVal
  let a : V := ⟨y,hy⟩
  have av : HolIsoAt v a := HolIsoAt.subtype_val (hV.mem_nhds hy)
  have e : (compactPush v hv.isLocalHomeomorph).H _ (compactPoint d a) =
      compactPoint d y := compactPush_point p f hf v hv a av (af _)
  rw [← e,← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← compactPush_comp]
  have huv : IsOpenEmbedding (u.comp v) :=
    (hu.comp hv.isLocalHomeomorph).isOpenEmbedding_of_injective
      (fun b c eq => Subtype.ext (inj b.2 c.2 eq))
  exact compactPush_point q g hg (u.comp v) huv a ((au y).comp (f := v) av) (ag _)

include af ag in
/-- Integration commutes with the covariant sum on compactly supported germs
along any local biholomorphism. -/
theorem compactTrace_push_local (u : C(Y,Z)) (hu : IsLocalHomeomorph u)
    (au : ∀ y, HolIsoAt u y) (x : (compact Y).H (2*d)) :
    compactTrace q g hg ((compactPush u hu).H _ x) = compactTrace p f hf x := by
  have e : (compactTrace q g hg).comp ((compactPush u hu).HLinear (Hom.linear_rat _) _) =
      compactTrace p f hf := by
    apply compactTrace_ext p f hf af
    intro y
    rw [LinearMap.comp_apply,Hom.HLinear_apply,
      compactPush_point_local p f hf q g hg af ag u hu au y,
      compactTrace_point q g hg _ (ag _),compactTrace_point p f hf _ (af _)]
  exact DFunLike.congr_fun e x

end StackMHS.Betti.OpenPD
