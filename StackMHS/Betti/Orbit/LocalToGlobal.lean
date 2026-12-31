/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/LocalToGlobal.lean,
Git blob ee43ba7e70f5a0b089a1b880774913166d1c7495.
-/
module

public import StackMHS.Betti.Orbit.Patch
public import StackMHS.Betti.Orbit.Pullback

/-!
# Descent by comparison of flabby complexes

At a representative x the pullback on ordinary stalks factors through
the stalk of invariant sections. The composite is a quasi-isomorphism
by local contractibility, and the second arrow is injective on cohomology
by finite averaging. Thus the first arrow is a quasi-isomorphism as well.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Set Topology Filter
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti (Zone)
open TopologicalSpace

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)

/-- Orbit projection before changing to the chosen simplicial nerve. -/
def quotientMap : C(space G b,Orbit G b) :=
  ⟨orbit G b,(isQuotientMap_orbit G b).continuous⟩

def toFixed : cochains (Orbit G b) ⟶ₖ fixedCx G b :=
  (objFixed G b).lift (pull (quotientMap G b)) fun _ u => by
    apply (Sections.mem_fixed _ _ _).mpr
    have e : (quotientMap G b).comp (src G b) = (quotientMap G b).comp (tgt G b) :=
      ContinuousMap.ext (orbit_source G b)
    rw [← pull_comp_apply,← pull_comp_apply,e]

variable (x : space G b)

/-- The local map lands in invariant germs since every germ can be
represented by a global cochain. -/
def localPull : Zone.stalk ℚ (orbit G b x) ⟶ₖ (germsAt G b x).cx :=
  (germsAt G b x).lift (Zone.stalkPull (quotientMap G b) x) fun i v => by
    obtain ⟨u,rfl⟩ := eval_surjective (orbit G b x) v
    exact ⟨(toFixed G b).f i u, eval_pull (quotientMap G b) u x⟩

theorem localPull_eval (i : ℤ) (u : (cochains (Orbit G b)).E i) :
    (localPull G b x).f i ((eval (orbit G b x)).f i u) =
      (germMap G b x).f i ((toFixed G b).f i u) :=
  (germsAt G b x).val_ext (eval_pull (quotientMap G b) u x).symm

def pullAt {q : Orbit G b} (e : orbit G b x = q) :
    Zone.stalk ℚ q ⟶ₖ (germsAt G b x).cx := by
  subst q
  exact localPull G b x

theorem pullAt_eval {q : Orbit G b} (e : orbit G b x = q)
    (i : ℤ) (u : (cochains (Orbit G b)).E i) :
    (pullAt G b x e).f i ((eval q).f i u) = (germMap G b x).f i ((toFixed G b).f i u) := by
  subst q
  exact localPull_eval G b x i u

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    (hX : Betti.BettiRegular (space G b)) (hQ : Betti.BettiRegular (Orbit G b))

include hX hQ in
theorem pullAt_qiso {q : Orbit G b} (e : orbit G b x = q) :
    (pullAt G b x e).Qiso := by
  subst q
  have h : ((germsAt G b x).ι.comp (localPull G b x)).Qiso :=
    Zone.qiso_stalkPull (quotientMap G b) hQ hX x
  intro i
  have hi := h i
  rw [Cx.Hom.comp_H] at hi
  change Function.Bijective ((localPull G b x).H i)
  refine ⟨fun _ _ e => hi.1 (congrArg ((germsAt G b x).ι.H i) e), fun y => ?_⟩
  obtain ⟨a,ha⟩ := hi.2 ((germsAt G b x).ι.H i y)
  exact ⟨a,germ_injective G b x i ha⟩

variable {h : Faces (nerve G)} {c : (cochains (level b (nerve G) 0)).E 0}
    (hn : Normalized b h c)

include hn hX hQ in
theorem toFixed_qiso : (toFixed G b).Qiso := by
  have := hQ.metrizable
  have := hX.metrizable
  exact (flabby_cochains _).qiso (flabby_fixed G b hn) (toFixed G b)
    (fun q => pullAt G b _ (orbit_rep G b q))
    (fun q => pullAt_eval G b _ (orbit_rep G b q))
    (fun q => pullAt_qiso G b _ hX hQ (orbit_rep G b q))

omit [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] in
def nerveFixed : fixedCx G b ⟶ₖ invariant b (nerve G) :=
  (rows b (nerve G)).lift ((objPull G b).comp (forgetFixed G b))
    fun _ a => (mem_rows b _ _).mpr ((objPull_fixed G b _).mpr ((objFixed G b).val_mem a))

omit [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] in
theorem nerveFixed_bijective (i : ℤ) : Function.Bijective ((nerveFixed G b).f i) := by
  constructor
  · intro u v e
    exact (toLevel_bijective G b i).1 ((levelFixed G b).val_ext
      (congrArg ((rows b (nerve G)).ι.f i) e))
  · intro y
    obtain ⟨a,ha⟩ := (toLevel_bijective G b i).2
      ((levelFixed G b).sub _ ((mem_rows b _ _).mp ((rows b (nerve G)).val_mem y)))
    exact ⟨a, (rows b (nerve G)).val_ext (congrArg ((levelFixed G b).ι.f i) ha)⟩

include hn hX hQ in
theorem invariantPull_qiso : (invariantPull G b).Qiso := by
  have e : invariantPull G b = (nerveFixed G b).comp (toFixed G b) := by
    apply Cx.Hom.ext
    intro i a
    exact (rows b (nerve G)).val_ext
      (pull_comp_apply (quotientMap G b) (homeoMap (objHomeo G b)) a)
  rw [e]
  exact ((nerveFixed G b).qiso_of_bijective (nerveFixed_bijective G b)).comp
    (toFixed_qiso G b hX hQ hn)

end StackMHS.OrbitComparison
