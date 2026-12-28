module

public import StackMHS.Duality.GermDetectPoint
public import StackMHS.Duality.GermDetectLocal

/-!
# Testing the class of an orbit on a proper compactification

Suppose a map to the quotient is locally lifted to objects by q over p.
If one orbit has a finite nonempty inverse image and q is étale at
the lifts, the normalized chart cocycle pulls back to a top class
whose integral is the number of inverse images.
-/

@[expose] public noncomputable section

open Set Function Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum.Detect

open Slice

variable {B Y W P : Type} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace P] [Plots W] {i : C(B,Y)} {j : C(W,Y)}
    {d : ℕ} (A : CompactPair i j d)

/-- Restrict a vanishing germ to the actual open in a compactification. -/
def readCompact : (vanishing (range i)).cx ⟶ₖ compact W :=
  (Slice.compactSupport W).lift ((pull j).comp (vanishing (range i)).ι) (by
    have := A.compact
    intro n c
    let z := (vanishing (range i)).ι.f n c
    have hs : support z ⊆ range j := by
      have h := (mem_vanishing_iff _ z).mp ((vanishing (range i)).val_mem c)
      rwa [A.range_eq,compl_compl] at h
    change IsCompact (support ((pull j).f n z))
    rw [support_pull_eq _ A.openEmbedding.isLocalHomeomorph,
      A.openEmbedding.isInducing.isCompact_iff,image_preimage_eq_of_subset hs]
    exact (isClosed_support _).isCompact)

theorem val_readCompact {n : ℤ} (z : (vanishing (range i)).cx.E n) :
    (val W).f n ((readCompact A).f n z) = (pull j).f n ((vanishing (range i)).ι.f n z) :=
  rfl

def testTrace {Z : Cx.{0}} [Z.Scalar ℚ] (sp : Z ⟶ₖ (vanishing (range i)).cx) :
    Module.Dual ℚ (Z.H (2*d)) :=
  (OpenPD.compactTrace A (.id W) .id).comp (((readCompact A).comp sp).H _).toRatLinearMap

theorem testTrace_apply {Z : Cx.{0}} [Z.Scalar ℚ] (sp : Z ⟶ₖ (vanishing (range i)).cx)
    (a : Z.H (2*d)) :
    testTrace A sp a = OpenPD.compactTrace A (.id W) .id
      ((readCompact A).H _ (sp.H _ a)) := by
  change OpenPD.compactTrace A (.id W) .id (((readCompact A).comp sp).H _ a) = _
  rw [Cx.Hom.comp_H,AddMonoidHom.comp_apply]

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    (p : C(P,Y)) (q : C(P,space G b)) {U : Set (space G b)}

/-- Points of the testing space lying over the orbit, counted without lifts. -/
def orbitFiber (x : space G b) : Set Y :=
  {y | ∃ v, p v = y ∧ orbit G b (q v) = orbit G b x}

omit [Plots W] in
theorem orbitFiber_nonempty (s : Sections.Saturated (src G b) (tgt G b) U)
    (e : p ⁻¹' range j = q ⁻¹' U) {x : space G b} (hx : x ∈ U)
    (hne : (orbitFiber p q x).Nonempty) : (j ⁻¹' orbitFiber p q x).Nonempty := by
  obtain ⟨_,v,rfl,hv⟩ := hne
  have h : v ∈ p ⁻¹' range j := by
    rw [e,Set.mem_preimage,← saturated_iff.mp s]
    exact ⟨_,hx,hv.symm⟩
  obtain ⟨w,hw⟩ := h
  exact ⟨w,v,hw.symm,hv⟩

variable [Plots Y] [Plots P] (hp : ∀ v, HolIsoAt p v) (hs : Surjective p)
    (hj : ∀ w, HolIsoAt j w)

include hp hs in
theorem support_test {n : ℤ} (z : (vanishing (range i)).cx.E n)
    (c : (cochains (space G b)).E n)
    (hz : (pull p).f n ((vanishing (range i)).ι.f n z) = (pull q).f n c)
    {x : space G b} (hc : support c ⊆ {y | orbit G b y = orbit G b x}) :
    support ((val W).f n ((readCompact A).f n z)) ⊆ j ⁻¹' orbitFiber p q x := by
  rw [val_readCompact]
  intro w hw
  obtain ⟨v,hv⟩ := hs (j w)
  refine ⟨v,hv,hc (support_pull q c ?_)⟩
  rw [← hz,support_pull_eq _ (HolIsoAt.isLocalHomeomorph hp),mem_preimage,hv]
  exact support_pull j _ hw

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    [Smooth (objects G).π] [CompactSpace (Orbit G b)] (hd : ∀ x, (objects G).π.rdim x = d)
    (sp : Sections.compacts (src G b) (tgt G b) U ⟶ₖ (vanishing (range i)).cx)
    (hsp : ∀ n c, (pull p).f n ((vanishing (range i)).ι.f n (sp.f n c)) =
      (pull q).f n ((Sections.forget _ _ _).f n c))

include hp hs hj hd hsp in
theorem point_test (o : IsOpen U) (s : Sections.Saturated (src G b) (tgt G b) U)
    {x : space G b} (hx : x ∈ U) (hfin : (orbitFiber p q x).Finite)
    (hq : ∀ v, orbit G b (q v) = orbit G b x → HolIsoAt q v) :
    ∃ c : (Sections.compacts (src G b) (tgt G b) U).E (2*d),
      (Sections.compacts (src G b) (tgt G b) U).Cycle c ∧
      support ((Sections.forget _ _ _).f _ c) ⊆ {y | orbit G b y = orbit G b x} ∧
      testTrace A sp ((Sections.compacts _ _ _).cl c) =
        (Nat.card (j ⁻¹' orbitFiber p q x) : ℚ) := by
  obtain ⟨C,L,w,c,hw,sw,tw,hc,ec,sc⟩ := orbit_point hd o s hx
  refine ⟨c,hc,sc,?_⟩
  have he := hfin.preimage A.openEmbedding.injective.injOn
  let z := (readCompact A).f _ (sp.f _ c)
  rw [testTrace_apply,sp.H_cl hc,Cx.Hom.H_cl _ (hc.map sp)]
  have sz := support_test A p q hp hs _ _ (hsp _ c) sc
  conv => rhs; rw [← mul_one (Nat.card _ : ℚ)]
  apply sum_contributions he _ 1 z ((hc.map sp).map _) sz
  intro y hy
  obtain ⟨v,hv,h⟩ := hy
  obtain ⟨r,hr,ht⟩ := (orbit_eq_iff G b).mp h
  obtain ⟨D,u,f,g,k,hf,af,hg,ag,fy,gx,ef,ek,eg⟩ :=
    common_neighborhood (hp v) (hq v h) (hj y) (holIsoAt_incl C.isOpen (center C))
      (holIsoAt_src G b r) (holIsoAt_tgt G b r) hv hr.symm ht
  have ez : (pull f).f _ ((val W).f _ z) = (pull g).f _ ((val C.domain).f _ w) := by
    rw [← ec]
    exact pull_common ef ek eg
      (Sections.val_fixed _ _ ((Sections.supported _ _ _).val c)) (hsp _ c)
  rw [← fy,← tw]
  exact local_contribution (L.compactPair hd) L.lift (L.lift_open C.isOpen) A (.id W) .id
    (L.lift_hol C.isOpen) (fun _ => HolIsoAt.id) f hf af g hg ag u w hw (gx.symm ▸ sw) z ez

end StackMHS.Betti.GermSum.Detect
