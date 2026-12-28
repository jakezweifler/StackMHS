module

public import StackMHS.Duality.GermSliceChart
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Extending invariant singular cochains from a slice

A simplex of arrows connecting two simplices in a chart lies in one
sheet, since a simplex is connected. Thus a strictly invariant cochain
has a well-defined value on every class of simplices meeting the chart.
Extend that function by zero on the remaining classes. Only degreewise
existence is needed, with no assertion that this extension commutes
with the differential.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids CategoryTheory
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)
    (T : Type) [TopologicalSpace T]

/-- Orbits of T-shaped families under continuous families of arrows. -/
def familySetoid : Setoid C(T,space G b) where
  r u v := ∃ a : C(T,relations G b), (src G b).comp a = u ∧ (tgt G b).comp a = v
  iseqv := by
    constructor
    · intro u
      refine ⟨((identity G).an b).comp u, ContinuousMap.ext fun z => ?_,
        ContinuousMap.ext fun z => ?_⟩
      · change (mapOver G.source).pt ((mapOver G.identity).pt (u z)) = _
        rw [← SFT.pt_comp, ← mapOver_comp, G.source_identity, mapOver_id, SFT.pt_id]
      · change (mapOver G.target).pt ((mapOver G.identity).pt (u z)) = _
        rw [← SFT.pt_comp, ← mapOver_comp, G.target_identity, mapOver_id, SFT.pt_id]
    · rintro _ _ ⟨a,rfl,rfl⟩
      refine ⟨((mapOver G.inverse).an b).comp a, ContinuousMap.ext fun z => ?_,
        ContinuousMap.ext fun z => ?_⟩
      · change (mapOver G.source).pt ((mapOver G.inverse).pt (a z)) = (mapOver G.target).pt _
        rw [← SFT.pt_comp, ← mapOver_comp, G.source_inverse]
      · change (mapOver G.target).pt ((mapOver G.inverse).pt (a z)) = (mapOver G.source).pt _
        rw [← SFT.pt_comp, ← mapOver_comp, G.target_inverse]
    · rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨d,h,rfl⟩
      let v : C(T,Composable G b) :=
        ⟨fun z => ⟨(d z, a z), DFunLike.congr_fun h z⟩,
          (d.continuous.prodMk a.continuous).subtype_mk _⟩
      exact ⟨⟨_,(continuous_multiply G b).comp v.continuous⟩,
        ContinuousMap.ext fun z => source_multiply G b (v z),
        ContinuousMap.ext fun z => target_multiply G b (v z)⟩

variable {G b T} {x : space G b} (A : SchemeChart G b x)
    {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V)

theorem single_label [ConnectedSpace T] (u v : C(T,V))
    (he : (familySetoid G b T).r ((incl V).comp u) ((incl V).comp v)) :
    ∃ g, (homeoMap (action A hV hst g)).comp u = v := by
  obtain ⟨a,hs,ht⟩ := he
  have hmem (z : T) : a z ∈ A.arrows := by
    change src G b (a z) ∈ A.domain ∧ tgt G b (a z) ∈ A.domain
    rw [show src G b (a z) = (u z).val from DFunLike.congr_fun hs z,
      show tgt G b (a z) = (v z).val from DFunLike.congr_fun ht z]
    exact ⟨hV (u z).property,hV (v z).property⟩
  let w : C(T,A.arrows) := ⟨fun z => ⟨a z,hmem z⟩,a.continuous.subtype_mk _⟩
  let _ : TopologicalSpace (Isotropy G b x) := ⊥
  have : DiscreteTopology (Isotropy G b x) := ⟨rfl⟩
  have hc := (IsLocallyConstant.iff_continuous _).mpr (A.continuous_label.comp w.continuous)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty T)
  let g := A.label (w z₀)
  refine ⟨g,ContinuousMap.ext fun z => ?_⟩
  have hg : A.label (w z) = g :=
    hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ z₀)
  obtain ⟨y,hy⟩ := (A.label_eq (w z) g).mp hg
  change A.branch g y = a z at hy
  have hy' : y = embed A hV (u z) := Subtype.ext
    ((A.source g y).symm.trans ((congrArg (src G b) hy).trans (DFunLike.congr_fun hs z)))
  subst y
  exact Subtype.ext ((A.target g _).symm.trans
    ((congrArg (tgt G b) hy).trans (DFunLike.congr_fun ht z)))

/-- Degreewise extension of a strictly invariant singular cochain. -/
theorem extend_strict {i : ℤ} (c : (Betti.cochain ℚ V).E i)
    (hc : ∀ g, (Betti.pull ℚ (homeoMap (action A hV hst g))).f i c = c) :
    ∃ d : (Betti.cochain ℚ (space G b)).E i,
      (Betti.pull ℚ (src G b)).f i d = (Betti.pull ℚ (tgt G b)).f i d ∧
      (Betti.pull ℚ (incl V)).f i d = c := by
  cases i with
  | negSucc n => exact ⟨0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | ofNat n =>
    let Q := familySetoid G b (Betti.simplex n)
    let p : C(Betti.simplex n,V) → Quotient Q :=
      fun u => Quotient.mk Q ((incl V).comp u)
    let a := Betti.eval n rfl c
    have hf : Function.FactorsThrough a p := by
      intro u v he
      obtain ⟨g,rfl⟩ := single_label A hV hst u v (Quotient.exact he)
      exact congrArg (fun b => Betti.eval n rfl b u) (hc g).symm
    let f := Function.extend p a (fun _ => 0)
    refine ⟨(Betti.eval n rfl).symm (fun z => f (Quotient.mk Q z)),?_,?_⟩
    · refine Betti.eval_ext n rfl fun z => ?_
      exact congrArg f (Quotient.sound (s := Q) ⟨z,rfl,rfl⟩)
    · refine Betti.eval_ext n rfl fun z => ?_
      exact hf.extend_apply (fun _ => 0) z

end StackMHS.Betti.GermSum.Slice
