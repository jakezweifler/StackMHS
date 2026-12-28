module

public import StackMHS.Duality.OpenPDCompact

/-!
# Poincaré duality and trace on compactly supported germs

The trace on a manifold open uses no chosen compactification of that
open. It is computed in a compactification of the ambient chart and
commutes with extension by zero.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

open Cx GermSum GermSum.Slice

variable {X D U Y Z : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace Y] [TopologicalSpace Z] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ} (p : CompactPair b j d)
  (f : C(Y,U)) (hf : IsOpenEmbedding f) {i k n : ℤ}

/-- Proper pullback on compactly supported germs. -/
def compactProperPull (u : C(Y,Z)) (hu : IsProperMap u) : compact Z ⟶ₖ compact Y :=
  (pull u).restrict (A := compactSupport Z) (B := compactSupport Y)
    (fun _ c hc => (hu.isCompact_preimage hc).of_isClosed_subset
      (isClosed_support _) (support_pull _ c))

lemma properPull_homeo (g : Y ≃ₜ Z) :
    compactProperPull (homeoMap g) g.isProperMap = compactPull g := rfl

lemma compactCup_bilinear (Y : Type) [TopologicalSpace Y] :
    (compactCup Y).Bilinear ℚ := by
  exact ((cupZ_bilin _).pre Hom.linear_id (Hom.linear_rat _)).codRestrict _

/-- From supported zones in the compactification to compactly supported germs. -/
def supportEquiv (p : CompactPair b j d) (f : C(Y,U)) (hf : IsOpenEmbedding f) (k : ℤ) :
    L ℚ (range (j.comp f)) k ≃ₗ[ℚ] (compact Y).H k := by
  have := p.compact
  have := p.regular.metrizable
  have := (p.openEmbedding.comp hf).isEmbedding.t2Space
  exact LinearEquiv.ofBijective
    ((compactRead (j.comp f) (p.openEmbedding.comp hf) rfl).HLinear (Hom.linear_rat _) k)
    (qiso_compactRead _ _ _ k)

lemma supportEquiv_apply [CompactSpace X] (z : L ℚ (range (j.comp f)) k) :
    supportEquiv p f hf k z =
      (compactRead (j.comp f) (p.openEmbedding.comp hf) rfl).H k z := rfl

omit [Plots U] in
lemma range_comp_subset (j : C(U,X)) (f : C(Y,U)) : range (j.comp f) ⊆ range j :=
  range_subset_iff.mpr fun _ => mem_range_self _

/-- Integration on compactly supported germs of an open in the manifold chart. -/
def compactTrace (p : CompactPair b j d) (f : C(Y,U)) (hf : IsOpenEmbedding f) :
    Module.Dual ℚ ((compact Y).H (2*d)) :=
  ((trace p ℚ).comp (send (range_comp_subset j f))).comp
    (supportEquiv p f hf (2*d)).symm.toLinearMap

lemma compactTrace_support (z : L ℚ (range (j.comp f)) (2*d)) :
    compactTrace p f hf (supportEquiv p f hf _ z) =
      trace p ℚ (send (range_comp_subset j f) z) := by
  change trace p ℚ (send _ ((supportEquiv p f hf _).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma compactTrace_natural [T2Space Y] [MetrizableSpace Z]
    (g : C(Z,U)) (hg : IsOpenEmbedding g) (u : C(Y,Z)) (hu : IsOpenEmbedding u)
    (e : g.comp u = f) (x : (compact Y).H (2*d)) :
    compactTrace p g hg ((compactPush u hu.isLocalHomeomorph).H _ x) =
      compactTrace p f hf x := by
  have := p.compact
  have := p.regular.metrizable
  have h : range (j.comp f) ⊆ range (j.comp g) := by
    rw [← e,← ContinuousMap.comp_assoc]
    exact range_comp_subset _ _
  obtain ⟨z,rfl⟩ := (supportEquiv p f hf _).surjective x
  have r : (compactPush u hu.isLocalHomeomorph).H _ (supportEquiv p f hf _ z) =
      supportEquiv p g hg _ (send h z) := by
    have eq : (j.comp g).comp u = j.comp f := by rw [ContinuousMap.comp_assoc,e]
    rw [supportEquiv_apply,supportEquiv_apply]
    change _ = (compactRead _ _ _).H _ ((incl h).H _ z)
    rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,compactRead_natural _ _ _ _ _ _ _ hu eq h,
      Cx.Hom.comp_H,AddMonoidHom.comp_apply]
  rw [r,compactTrace_support,compactTrace_support,send_comp]

/-- The compact germ pairing agrees with cup and the compactification trace. -/
lemma compactCup_support (e : i+k=2*d) (x : H ℚ (ord (range (j.comp f))) i)
    (y : L ℚ (range (j.comp f)) k) :
    compactTrace p f hf ((compactCup Y).H e
      ((ordRead (j.comp f) (p.openEmbedding.comp hf) rfl).H i x)
      (supportEquiv p f hf k y)) =
      pair (trace p ℚ) (range_comp_subset j f) e x y := by
  have := p.compact
  rw [supportEquiv_apply,← (read_cup _ _ _).H, pair_apply,
    ← compactTrace_support p f hf, supportEquiv_apply]
  rfl

/-- Geometric duality for arbitrary analytic opens in a manifold chart. -/
theorem bijective_compactCup (e : i+k=2*d) :
    Bijective (((compactCup Y).HLinear (compactCup_bilinear Y) e).compr₂
      (compactTrace p f hf)) := by
  let r := ordRead (j.comp f) (p.openEmbedding.comp hf) rfl
  have hr : Bijective (r.H i) := qiso_ordRead _ _ _ _
  have hc := LinearMap.dualMap_bijective_iff.mpr (supportEquiv p f hf k).bijective
  rw [← Bijective.of_comp_iff _ hr, ← hc.of_comp_iff']
  have h := range_comp_subset j f
  have cmp : (supportEquiv p f hf k).toLinearMap.dualMap ∘
      ((((compactCup Y).HLinear (compactCup_bilinear Y) e).compr₂ (compactTrace p f hf)) ∘ r.H i) =
      ⇑(pair (trace p ℚ) h e) := by
    funext x
    apply LinearMap.ext
    exact compactCup_support p f hf e x
  rw [cmp]
  exact (equiv p ℚ (p.openEmbedding.comp hf).isOpen_range h e).bijective

/-- The induced cochain map to the shifted dual is a quasi-isomorphism. -/
theorem compact_qiso :
    (dual.cup (compactCup Y) (compactCup_bilinear Y) (compactTrace p f hf)).Qiso := by
  intro i
  have e : i+(2*d-i)=2*d := by omega
  exact (dual.bijective_cup_iff e _ _ _).mpr (bijective_compactCup p f hf e)

end StackMHS.Betti.OpenPD
