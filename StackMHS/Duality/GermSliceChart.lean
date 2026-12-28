module

public import StackMHS.Duality.OrbitSlice
public import StackMHS.Betti.An.Arrow
public import StackMHS.Duality.GermSliceCompact

/-!
# Stable open subsets of local finite-action charts

An intersection of orbit opens need not contain the center of the
original chart. Restrict the action and its branches to any stable
subset, retaining all arrows between its points.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)

abbrev space := (objects G).pt b
abbrev relations := (arrows G).pt b
abbrev src : C(relations G b,space G b) := (source G).an b
abbrev tgt : C(relations G b,space G b) := (target G).an b

abbrev saturation (V : Set (space G b)) := orbit G b ⁻¹' (orbit G b '' V)

abbrev incl {X : Type} [TopologicalSpace X] (V : Set X) : C(V,X) :=
  ⟨Subtype.val,continuous_subtypeVal⟩

variable {G b} {x : space G b} (A : SchemeChart G b x) {V : Set (space G b)}

/-- Stability under the finite group of the chosen chart. -/
def Stable (V : Set (space G b)) : Prop :=
  ∀ g (y : A.domain), y.val ∈ V → (A.action g y).val ∈ V

theorem stable_preimage (O : Set (Orbit G b)) :
    Stable A (A.domain ∩ orbit G b ⁻¹' O) := by
  intro g y hy
  refine ⟨(A.action g y).property, ?_⟩
  have e : orbit G b y.val = orbit G b (A.action g y).val :=
    (orbit_eq_iff G b).mpr ⟨A.branch g y,A.source g y,A.target g y⟩
  change orbit G b (A.action g y).val ∈ O
  rw [← e]
  exact hy.2

variable (hV : V ⊆ A.domain) (hst : Stable A V)

abbrev embed : C(V,A.domain) := ⟨inclusion hV,continuous_inclusion hV⟩

def shift (g : Isotropy G b x) : C(V,V) :=
  ⟨fun y => ⟨(A.action g (embed A hV y)).val, hst g _ y.property⟩,
    (continuous_subtypeVal.comp ((A.action g).continuous.comp (embed A hV).continuous)).subtype_mk _⟩

theorem embed_shift (g : Isotropy G b x) (y : V) :
    embed A hV (shift A hV hst g y) = A.action g (embed A hV y) := rfl

theorem shift_mul (g h : Isotropy G b x) (y : V) :
    shift A hV hst (g*h) y = shift A hV hst g (shift A hV hst h y) := by
  apply Subtype.ext
  change (A.action (g*h) (embed A hV y)).val = _
  rw [map_mul]
  rfl

theorem shift_one (y : V) : shift A hV hst 1 y = y := by
  apply Subtype.ext
  change (A.action 1 (embed A hV y)).val = _
  rw [map_one]
  rfl

/-- Restricted action, with the same multiplication order as the chart. -/
def action : Isotropy G b x →* (V ≃ₜ V) where
  toFun g :=
    { toFun := shift A hV hst g
      invFun := shift A hV hst g⁻¹
      left_inv y := by rw [← shift_mul, inv_mul_cancel, shift_one]
      right_inv y := by rw [← shift_mul, mul_inv_cancel, shift_one]
      continuous_toFun := (shift A hV hst g).continuous
      continuous_invFun := (shift A hV hst g⁻¹).continuous }
  map_one' := Homeomorph.ext (shift_one A hV hst)
  map_mul' g h := Homeomorph.ext (shift_mul A hV hst g h)

abbrev arrow (g : Isotropy G b x) : C(V,relations G b) :=
  (A.branch g).comp (embed A hV)

theorem src_arrow (g : Isotropy G b x) :
    (src G b).comp (arrow A hV g) = incl V := ContinuousMap.ext fun _ => A.source g _

theorem tgt_arrow (g : Isotropy G b x) :
    (tgt G b).comp (arrow A hV g) = (incl V).comp (homeoMap (action A hV hst g)) :=
  ContinuousMap.ext fun _ => A.target g _

theorem orbit_eq_action (y z : V) :
    orbit G b y.val = orbit G b z.val ↔ ∃ g, action A hV hst g y = z := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := (localOrbit_eq_iff G b x A (embed A hV y) (embed A hV z)).mp he
    exact ⟨g,Subtype.ext (congrArg (fun u : A.domain => u.val) hg)⟩
  · rintro ⟨g,rfl⟩
    exact (orbit_eq_iff G b).mpr ⟨arrow A hV g y,A.source g _, A.target g _⟩

end StackMHS.Betti.GermSum.Slice
