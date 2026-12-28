module

public import StackMHS.Duality.GermFaces
public import StackMHS.Duality.GermSumCup

/-!
# Exact positive rows for rational germ cochains

The source sum of a positive cutoff is invariant under arrows, by the
two face squares in degree two. Its reciprocal is a rational 0-cochain,
so dividing the cutoff by that sum gives a normalized weight. Averaging
over the first face is then a row contraction, including for nonproper
étale source. This argument never differentiates the cutoff.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum

section Average

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [MetrizableSpace X] (f : C(E,X)) (hf : IsLocalHomeomorph f)
    (c : (cochains E).E 0) (hp : ProperSupport f c)

def average (i : ℤ) : (cochains E).E i →+ (cochains X).E i where
  toFun u := push f hf (act c u) (properSupport_of_subset f hp (support_act _ _))
  map_zero' := by
    have e : act c (0 : (cochains E).E i) = 0 := map_zero _
    have h : ProperSupport f (0 : (cochains E).E i) :=
      e ▸ properSupport_of_subset f hp (support_act c (0 : (cochains E).E i))
    exact (push_congr f hf (hd := h) e).trans (push_zero f hf h)
  map_add' u v := by
    have h : ProperSupport f (act c u + act c v) :=
      (act_add c u v) ▸ properSupport_of_subset f hp (support_act c (u+v))
    exact (push_congr f hf (hd := h) (act_add c u v)).trans (push_add f hf _ _ _ _ h)

theorem average_pull (h : push f hf c hp = weight (fun _ => 1))
    {i : ℤ} (x : (cochains X).E i) :
    average f hf c hp i ((pull f).f i x) = x := by
  change push f hf _ (properSupport_of_subset f hp (support_act _ _)) = x
  rw [push_act f hf c hp, h, act_one]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    [T2Space B] [MetrizableSpace Y] (q : C(B,Y)) (hq : IsLocalHomeomorph q)
    (k : C(B,E)) (g : C(Y,X)) (w : ∀ b, f (k b) = g (q b))
    (pb : ∀ e y, f e = g y → ∃! b, k b = e ∧ q b = y)

include w pb in
theorem average_square (d : (cochains B).E 0) (hd : ProperSupport q d)
    (e : (pull k).f 0 c = d) {i : ℤ} (x : (cochains E).E i) :
    average q hq d hd i ((pull k).f i x) = (pull g).f i (average f hf c hp i x) := by
  change push q hq _ (properSupport_of_subset q hd (support_act _ _)) =
    (pull g).f i (push f hf _ (properSupport_of_subset f hp (support_act _ _)))
  rw [pull_push f hf q hq k g w pb]
  apply push_congr
  rw [pull_act, e]

end Average

variable {S : Scheme.{0}} {s : S.pt ℂ} {Y : SimplicialObject (SFT S)} (h : Faces Y)

def Normalized (s : S.pt ℂ) (h : Faces Y) (c : (cochains (level s Y 0)).E 0) : Prop :=
  ∃ hc : ProperSupport (drop s Y 0) (along s Y 0 c), sumAlong h hc 0 = weight (fun _ => 1)

theorem normalize {c : (cochains (level s Y 0)).E 0}
    (hc : ProperSupport (drop s Y 0) (along s Y 0 c))
    (hn : ∀ x, 0 < degreeZero _ (sumAlong h hc 0) x) :
    ∃ d, Normalized s h d := by
  let N := sumAlong h hc 0
  let u := weight (fun x => (degreeZero _ N x)⁻¹)
  have inv : (pull (tip s Y)).f 0 u = (pull (drop s Y 0)).f 0 u := by
    have he := sumAlong_invariant h hc
    change (pull _).f 0 N = (pull _).f 0 N at he
    apply (degreeZero _).injective
    funext e
    have he' := congrFun (congrArg (degreeZero _) he) e
    rw [degreeZero_pull, degreeZero_pull] at he'
    rw [degreeZero_pull, degreeZero_pull, degreeZero_weight, he']
  have hu : act N u = weight (fun _ => 1) := by
    apply (degreeZero _).injective
    funext x
    rw [degreeZero_act, degreeZero_weight, degreeZero_weight]
    exact mul_inv_cancel₀ (hn x).ne'
  have e : along s Y 0 (act c u) =
      act (along s Y 0 c) ((pull (drop s Y 0)).f 0 u) := by
    rw [along_zero, along_zero, pull_act, inv]
  have hd : ProperSupport (drop s Y 0) (along s Y 0 (act c u)) := by
    rw [e]
    exact properSupport_of_subset _ hc (support_act _ _)
  refine ⟨act c u, hd, ?_⟩
  exact (push_congr _ (h.localHomeo s 0) (hd :=
    properSupport_of_subset _ hc (support_act _ _)) e).trans
      ((push_act _ _ _ hc u).trans hu)

theorem normalized_of_compact_cover (s : S.pt ℂ)
    (hj : IsProperMap (fun e => (drop s Y 0 e, tip s Y e)))
    (K : Set (level s Y 0)) (hk : IsCompact K)
    (hit : ∀ x, ∃ e, drop s Y 0 e = x ∧ tip s Y e ∈ K) :
    ∃ c, Normalized s h c := by
  obtain ⟨c, hc, hn⟩ := exists_positive_weight _ _ (h.localHomeo s 0) hj K hk hit
  have hc' : ProperSupport (drop s Y 0) (along s Y 0 c) := by rwa [along_zero]
  apply normalize h hc'
  intro x
  have e : sumAlong h hc' 0 = push _ (h.localHomeo s 0) _ hc :=
    push_congr _ _ (along_zero s Y c)
  rw [e]
  exact hn x

theorem positiveRows {c : (cochains (level s Y 0)).E 0} (hn : Normalized s h c) :
    PositiveRows (diagram (SFT.anFunctor s)) (augment Y) := by
  obtain ⟨hc, hone⟩ := hn
  apply positiveRows_of_contraction _ _ (fun p q =>
    average _ (h.localHomeo s p) _ (along_proper h hc p) q)
  · intro p q x
    exact average_pull _ _ _ _ (sumAlong_one h hc hone p) x
  · intro p i q x
    exact average_square _ (h.localHomeo s p) _ (along_proper h hc p) _
      (h.localHomeo s (p+1)) _ _ (h.comm s i) (h.lift s i) _ _
      (along_succ s Y i c) x

abbrev invariant (s : S.pt ℂ) (Y : SimplicialObject (SFT S)) :=
  invCx (SFT.anFunctor s) (augment Y)

/-- Descent to actual invariant rational germs, using the chosen normalized
weight only to prove bijectivity of the comparison. -/
def nerveEquiv {c : (cochains (level s Y 0)).E 0} (hn : Normalized s h c) (a : ℤ) :
    (invariant s Y).H a ≃ₗ[ℚ] SimplicialBetti.HB s ℚ Y a :=
  compare _ _ (positiveRows h hn) a

end StackMHS.Betti.GermSum
