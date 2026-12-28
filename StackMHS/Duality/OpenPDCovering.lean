module

public import StackMHS.Duality.OpenPDTraceMaps
import StackMHS.Duality.EtaleTracePoints
import StackMHS.Betti.FiniteTransferLifts

/-!
# Trace under finite holomorphic covering maps of analytic opens

The compactly supported point class pulls back to a sum indexed by its
finite fibre. This remains true for empty fibres. With constant fibre
cardinality the pullback multiplies the trace by that cardinality.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

open Cx GermSum GermSum.Slice
attribute [local instance] Purity.assemblyStep

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [Plots Y] [Plots Z]
  [T2Space Y] [T2Space Z] {d : ℕ}

lemma properPull_point (u : C(Y,Z)) (hu : IsProperMap u) (z : Z)
    (S : Set Y) [Fintype S] (hs : u ⁻¹' {z} = S) (au : ∀ y ∈ S, HolIsoAt u y)
    (ry : BettiRegular Y) (dy : PureDim Y d) (pz : PureSupport d ({z} : Set Z)) :
    (compactProperPull u hu).H _ (compactPoint d z) =
      ∑ y : S, compactPoint d y.val := by
  have tr := pz.normal.transverse (f := u) hs au
  have ps : PureSupport d S := ⟨ry,.discrete,(toFinite S).isClosed,tr.normal⟩
  have eq : pullZH u (pre_supp tr.compl) (orientation d z) =
      ∑ y : S, send (singleton_subset_iff.mpr y.2) (orientation d y.val) := by
    apply (bij_read ℚ ps.closed _).injective
    erw [← subPull_readSub u tr.compl, read_orientation, ps.subPull_theta ℚ pz tr,
      EtaleTrace.theta_sum ℚ ps dy, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [EtaleTrace.summand,← read_orientation,subForget_readSub]
    rfl
  rw [compactPoint,properPull_toCompact _ _ tr.compl _ (toFinite S).isCompact,
    eq,map_sum]
  exact Finset.sum_congr rfl fun y _ =>
    toCompact_send isCompact_singleton _ (singleton_subset_iff.mpr y.2) _

variable {X D U X' D' U' : Type}
  [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace X'] [TopologicalSpace D'] [TopologicalSpace U']
  [Plots U] [Plots U'] {b : C(D, X)} {j : C(U, X)}
  {b' : C(D', X')} {j' : C(U', X')}
  (p : CompactPair b j d) (f : C(Y,U)) (hf : IsOpenEmbedding f)
  (q : CompactPair b' j' d) (g : C(Z,U')) (hg : IsOpenEmbedding g)
  (af : ∀ y, HolIsoAt f y) (ag : ∀ z, HolIsoAt g z)

include af ag q hg in
/-- The compact trace of the pullback of a single point is its fibre cardinality. -/
theorem compactTrace_pull_point (u : C(Y,Z)) (hu : IsProperMap u)
    (au : ∀ y, HolIsoAt u y) (z : Z) :
    compactTrace p f hf ((compactProperPull u hu).H _ (compactPoint d z)) =
      (Nat.card (u ⁻¹' {z}) : ℚ) := by
  have fin := (FiniteCover.of_proper hu (HolIsoAt.isLocalHomeomorph au)).finite z
  let _ := fin.fintype
  have ry := p.regular_open.of_isOpenEmbedding hf
  have dy : PureDim Y d := fun y => (af y).hasDim_iff.mpr (p.dim _)
  have pz : PureSupport d ({z} : Set Z) := .singleton
    (q.regular_open.of_isOpenEmbedding hg) ((ag z).hasDim_iff.mpr (q.dim _))
  rw [properPull_point u hu z _ rfl (fun y _ => au y) ry dy pz,map_sum]
  simp [compactTrace_point p f hf _ (af _), Nat.card_eq_fintype_card]

include af ag in
/-- Integration after proper pullback along a finite local biholomorphism
of constant degree. No smooth compactification of either open is used. -/
theorem compactTrace_pull (u : C(Y,Z)) (hu : IsProperMap u)
    (au : ∀ y, HolIsoAt u y) {N : ℕ} (hn : ∀ z, Nat.card (u ⁻¹' {z}) = N)
    (x : (compact Z).H (2*d)) :
    compactTrace p f hf ((compactProperPull u hu).H _ x) =
      (N : ℚ) * compactTrace q g hg x := by
  have e : (compactTrace p f hf).comp
      ((compactProperPull u hu).HLinear (Hom.linear_rat _) _) =
      (N : ℚ) • compactTrace q g hg := by
    apply compactTrace_ext q g hg ag
    intro z
    rw [LinearMap.comp_apply,Hom.HLinear_apply,LinearMap.smul_apply,
      compactTrace_pull_point p f hf q g hg af ag u hu au z,
      compactTrace_point q g hg _ (ag _),hn,smul_eq_mul,mul_one]
  exact DFunLike.congr_fun e x

include af ag in
/-- Invariance of the compact trace under an analytic isomorphism. -/
theorem compactTrace_homeo (u : Y ≃ₜ Z) (au : ∀ y, HolIsoAt u y)
    (x : (compact Z).H (2*d)) :
    compactTrace p f hf ((compactPull u).H _ x) = compactTrace q g hg x := by
  have one (z : Z) : Nat.card ((homeoMap u) ⁻¹' {z}) = 1 := by
    have e : (homeoMap u) ⁻¹' {z} = {u.symm z} :=
      Set.ext fun _ => u.toEquiv.eq_symm_apply.symm
    rw [e]
    simp
  rw [← properPull_homeo,
    compactTrace_pull p f hf q g hg af ag (homeoMap u) u.isProperMap au one,
    Nat.cast_one,one_mul]

end StackMHS.Betti.OpenPD
