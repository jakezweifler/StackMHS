module

public import StackMHS.Duality.OrbitSliceAction
public import StackMHS.Geometry.ProperOrbit
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Continuous composition and actual isotropy on complex points

Identify a relative analytic point with an object in the evaluation
groupoid of the pinned Stacks presentation. Its automorphisms are exactly
the isotropy arrows. Composition on complex points is continuous by the
topological embedding of a scheme pullback in the product.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids Topology
open StackMHS.Descent.Groupoid

namespace StackMHS.Betti.OrbitSlice

variable {S : Scheme.{0}} (G : GroupoidScheme S)
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)

/-- Composable pairs in the analytic groupoid, with their subspace topology. -/
abbrev Composable := Pairs ((source G).pt (s := b)) ((target G).pt (s := b))

/-- The composition already defined by the scheme groupoid. -/
def multiply (p : Composable G b) : (arrows G).pt b :=
  (ptOverEquiv b G.arrows).symm (G.compose (ptOverEquiv b G.arrows p.val.1)
    (ptOverEquiv b G.arrows p.val.2) (congrArg (ptOverEquiv b G.objects) p.property))

@[simp] theorem source_multiply (p : Composable G b) :
    (source G).pt (multiply G b p) = (source G).pt p.val.2 :=
  (ptOverEquiv b G.objects).injective
    (groupoidCompose_source G (ptOverEquiv b G.arrows p.val.1)
      (ptOverEquiv b G.arrows p.val.2) (congrArg (ptOverEquiv b G.objects) p.property))

@[simp] theorem target_multiply (p : Composable G b) :
    (target G).pt (multiply G b p) = (target G).pt p.val.1 :=
  (ptOverEquiv b G.objects).injective
    (groupoidCompose_target G (ptOverEquiv b G.arrows p.val.1)
      (ptOverEquiv b G.arrows p.val.2) (congrArg (ptOverEquiv b G.objects) p.property))

theorem continuous_multiply : Continuous (multiply G b) := by
  let F := pullback.fst G.source G.target
  let H := pullback.snd G.source G.target
  have h : IsPullback F.left H.left G.source.left G.target.left :=
    (IsPullback.of_hasPullback G.source G.target).map (Over.forget _)
  let u (p : Composable G b) : (pullback G.source G.target).left.pt ℂ :=
    ⟨(pullback.lift (ptOverEquiv b G.arrows p.val.1)
      (ptOverEquiv b G.arrows p.val.2) (show ptOverEquiv b G.arrows p.val.1 ≫ G.source =
        ptOverEquiv b G.arrows p.val.2 ≫ G.target from
        congrArg (ptOverEquiv b G.objects) p.property)).left⟩
  have hu : Continuous u := by
    apply h.isEmbedding_pt.continuous_iff.mpr
    have h₁ : Continuous (fun p : Composable G b => p.val.1.val) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
    have h₂ : Continuous (fun p : Composable G b => p.val.2.val) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
    refine (h₁.prodMk h₂).congr fun p => Prod.ext ?_ ?_
    · exact Scheme.pt.ext (congrArg Over.Hom.left
        (pullback.lift_fst (ptOverEquiv b G.arrows p.val.1) (ptOverEquiv b G.arrows p.val.2)
          (show ptOverEquiv b G.arrows p.val.1 ≫ G.source =
            ptOverEquiv b G.arrows p.val.2 ≫ G.target from
            congrArg (ptOverEquiv b G.objects) p.property))).symm
    · exact Scheme.pt.ext (congrArg Over.Hom.left
        (pullback.lift_snd (ptOverEquiv b G.arrows p.val.1) (ptOverEquiv b G.arrows p.val.2)
          (show ptOverEquiv b G.arrows p.val.1 ≫ G.source =
            ptOverEquiv b G.arrows p.val.2 ≫ G.target from
            congrArg (ptOverEquiv b G.objects) p.property))).symm
  have hcont : Continuous (fun p : Composable G b => (multiply G b p).val) :=
    G.comp.left.continuous_pt.comp hu
  exact hcont.subtype_mk (fun p => (multiply G b p).property)

variable (x : (objects G).pt b)

/-- The object as a generalized point in the evaluation groupoid. -/
def evaluationPoint : G.Evaluation (Over.mk b.hom) := ptOverEquiv b G.objects x

/-- The isotropy group, without an effectiveness assumption. -/
abbrev Isotropy := Aut (evaluationPoint G b x)

/-- The arrow represented by the automorphism of this point. -/
def isotropyArrow (g : Isotropy G b x) : (arrows G).pt b :=
  (ptOverEquiv b G.arrows).symm g.asIso.hom.arrow

theorem isotropyArrow_injective : Function.Injective (isotropyArrow G b x) := by
  intro g h e
  apply Aut.ext
  apply Iso.ext
  exact GroupoidScheme.EvaluationHom.ext ((ptOverEquiv b G.arrows).symm.injective e)

theorem range_isotropyArrow :
    Set.range (isotropyArrow G b x) = {r | (source G).pt r = x ∧ (target G).pt r = x} := by
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(ptOverEquiv b G.objects).injective g.asIso.hom.source_eq,
      (ptOverEquiv b G.objects).injective g.asIso.hom.target_eq⟩
  · rintro ⟨hs, ht⟩
    let f : evaluationPoint G b x ⟶ evaluationPoint G b x :=
      ⟨ptOverEquiv b G.arrows r, congrArg (ptOverEquiv b G.objects) hs,
        congrArg (ptOverEquiv b G.objects) ht⟩
    exact ⟨Aut.of (asIso f), rfl⟩

/-- The composition order of the Stacks groupoid is the usual left
action order of automorphisms. -/
theorem multiply_isotropyArrow (g h : Isotropy G b x)
    (w : (source G).pt (isotropyArrow G b x g) = (target G).pt (isotropyArrow G b x h)) :
    multiply G b ⟨(isotropyArrow G b x g, isotropyArrow G b x h), w⟩ =
      isotropyArrow G b x (g*h) := rfl

end StackMHS.Betti.OrbitSlice
