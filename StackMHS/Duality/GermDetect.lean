module

public import StackMHS.Duality.GermDetectTrace
public import StackMHS.Duality.GermDetectZero

/-!
# Generically étale tests detect top supported cohomology

The pairing obtained by testing on a compactification is injective in
ordinary degree zero. Indeed, point classes see any locally constant
function on the good locus. The dimensions agree by rational duality
on the orbit space. Consequently any supported pullback compatible
with the action of degree zero is injective in top degree.
-/

@[expose] public noncomputable section

open Set Function Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum.Detect

open Slice Sections

variable {B Y W P : Type} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace P] [Plots Y] [Plots W] [Plots P]
    {i : C(B,Y)} {j : C(W,Y)} {d : ℕ} (A : CompactPair i j d) (hj : ∀ w, HolIsoAt j w)
    {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    [Etale (source G).hom] [IsProper (endpoints G).hom] [Smooth (objects G).π]
    [CompactSpace (Orbit G b)] (hd : ∀ x, (objects G).π.rdim x = d)
    {U : Set (space G b)} (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U)
    (p : C(P,Y)) (q : C(P,space G b)) (hp : ∀ v, HolIsoAt p v) (hs : Surjective p)
    (e : p ⁻¹' range j = q ⁻¹' U)
    (T : Set (space G b)) (hT : U ⊆ closure T)
    (hfin : ∀ x ∈ T, x ∈ U → (orbitFiber p q x).Finite)
    (hne : ∀ x ∈ T, x ∈ U → (orbitFiber p q x).Nonempty)
    (hq : ∀ x ∈ T, x ∈ U → ∀ v, orbit G b (q v) = orbit G b x → HolIsoAt q v)
    (sp : compacts (src G b) (tgt G b) U ⟶ₖ (vanishing (range i)).cx)
    (hsp : ∀ n c, (pull p).f n ((vanishing (range i)).ι.f n (sp.f n c)) =
      (pull q).f n ((Sections.forget _ _ _).f n c))

include A hj hd o s hp hs e hT hfin hne hq hsp

theorem injective_test :
    Injective (form (testTrace A sp) (zero_add _)) := by
  have : LocallyPathConnectedSpace (space G b) := locallyPathConnected_smooth (objects G).π b
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj a
  obtain ⟨f,rfl⟩ := read_surjective _ _ _ _ u
  suffices (read (src G b) (tgt G b) U).f _ f = 0 by rw [this,Cx.cl_zero]
  apply Detect.read_zero o f hu hT
  intro x xt xu
  obtain ⟨c,hc,sc,tc⟩ := point_test A p q hp hs hj hd sp hsp o s xu
    (hfin x xt xu) (hq x xt xu)
  let r := degreeZero _ ((Sections.val _ _).f 0 f) x
  have val_eq : ∀ y ∈ support ((Sections.forget _ _ _).f _ c),
      degreeZero _ ((Sections.val _ _).f 0 f) y = r := by
    intro y hy
    obtain ⟨w,hw,hw'⟩ := (orbit_eq_iff G b).mp (sc hy)
    change src G b w = y at hw
    change tgt G b w = x at hw'
    unfold r
    rw [← hw,← hw',← degreeZero_pull,← degreeZero_pull,val_fixed]
  have h := DFunLike.congr_fun ha ((compacts _ _ _).cl c)
  change testTrace A sp ((cup _ _ _).H (zero_add _) ((ordinary _ _ _).cl _) _) = 0 at h
  rw [Cx.Pairing.H_cl _ _ hu hc,act_scalar o f hu r c val_eq,Cx.cl_smul _ hc,
    map_smul,tc,smul_eq_mul] at h
  have : Finite (j ⁻¹' orbitFiber p q x) :=
    ((hfin x xt xu).preimage A.openEmbedding.injective.injOn).to_subtype
  have : Nonempty (j ⁻¹' orbitFiber p q x) :=
    (orbitFiber_nonempty p q s e xu (hne x xt xu)).to_subtype
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.card_pos.ne')

variable [Module.Finite ℚ ((compacts (src G b) (tgt G b) U).H (2*d))]

/-- Pullback to the testing compactification is injective on top supported
cohomology. The last implication follows from naturality of the cup product. -/
theorem injective_top
    (hker : ∀ a z, sp.H (2*d) z = 0 →
      sp.H (2*d) ((cup _ _ _).H (zero_add _) a z) = 0) :
    Injective (sp.H (2*d)) := by
  let u := form (testTrace A sp) (zero_add _)
  let r := form (integral hd o s) (zero_add (2*(d : ℤ)))
  have er := LinearEquiv.ofBijective r (integral_bijective hd o s _)
  have := Module.Finite.equiv er.symm
  have hu : Surjective u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank er.finrank_eq).mp
      (injective_test A hj hd o s p q hp hs e T hT hfin hne hq sp hsp)
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  obtain ⟨a,rfl⟩ := hu l
  change testTrace A sp ((cup _ _ _).H (zero_add _) a z) = 1 at hl
  rw [testTrace_apply,hker a z hz,map_zero,map_zero] at hl
  exact zero_ne_one hl

end StackMHS.Betti.GermSum.Detect
