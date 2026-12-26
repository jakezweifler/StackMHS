module

public import StackMHS.Descent.GroupoidMorita

/-!
# The self-product of the transporter

For F fully faithful the pairs (x, h : F x ⟶ y), (x', h' : F x' ⟶ y)
are classified by (x, h) and an arrow k : x ⟶ x'. Indeed F k = h'⁻¹ h.
Thus the projection of this self-product to its first factor is a base
change of the source map of G. This is the main geometric input for
descending smoothness of the transporter from local lifts.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.Groupoids.GroupoidScheme (EvaluationHom)

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G H : GroupoidScheme S} {T : Over S}

/-- In a triangle of generalized arrows, solve for the remaining edge. -/
theorem triangle_iff (a b c : T ⟶ H.arrows)
    (hs : a ≫ H.source = c ≫ H.source)
    (ht : b ≫ H.source = c ≫ H.target)
    (he : a ≫ H.target = b ≫ H.target) :
    H.compose a (c ≫ H.inverse) (by rw [Category.assoc, H.target_inverse, hs]) = b ↔
    c = H.compose (b ≫ H.inverse) a (by rw [Category.assoc, H.source_inverse, he]) := by
  let x : H.Evaluation T := c ≫ H.source
  let y : H.Evaluation T := c ≫ H.target
  let z : H.Evaluation T := a ≫ H.target
  let i : x ⟶ z := ⟨a, hs, rfl⟩
  let j : y ⟶ z := ⟨b, ht, he.symm⟩
  let k : x ⟶ y := ⟨c, rfl, rfl⟩
  have aux : inv k ≫ i = j ↔ k = i ≫ inv j := by
    constructor
    · intro h
      rw [← h]
      simp
    · intro h
      rw [h]
      simp
  have tri : (inv k ≫ i).arrow = j.arrow ↔ k.arrow = (i ≫ inv j).arrow := by
    constructor
    · exact fun h => congrArg (fun l => l.arrow) (aux.mp (EvaluationHom.ext h))
    · exact fun h => congrArg (fun l => l.arrow) (aux.mpr (EvaluationHom.ext h))
  simp only [comp_arrow, inv_arrow] at tri
  exact tri

variable (f : GroupoidScheme.Hom G H)

local notation "𝒫" => pullback f.mapObjects H.source
local notation "p" => pullback.fst f.mapObjects H.source
local notation "q" => pullback.snd f.mapObjects H.source
local notation "D" => pullback p G.source
local notation "u" => pullback.fst p G.source
local notation "k" => pullback.snd p G.source

theorem translate_match : (u ≫ q) ≫ H.source = ((k ≫ f.mapArrows) ≫ H.inverse) ≫ H.target := by
  rw [Category.assoc, Category.assoc, H.target_inverse, Category.assoc, f.map_source,
    ← pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]

/-- Translate (x, h) by k : x ⟶ x', obtaining (x', h ∘ F(k)⁻¹). -/
def translate : D ⟶ 𝒫 :=
  pullback.lift (k ≫ G.target)
    (H.compose (u ≫ q) ((k ≫ f.mapArrows) ≫ H.inverse) (translate_match f))
    (by rw [groupoidCompose_source, Category.assoc, Category.assoc, H.source_inverse,
        Category.assoc, f.map_target])

theorem translate_target : translate f ≫ p = k ≫ G.target :=
  pullback.lift_fst _ _ _

theorem translate_arrow :
    translate f ≫ q = H.compose (u ≫ q) ((k ≫ f.mapArrows) ≫ H.inverse) (translate_match f) :=
  pullback.lift_snd _ _ _

theorem translate_reach : u ≫ reach f = translate f ≫ reach f := by
  rw [reach, ← Category.assoc, ← Category.assoc, translate_arrow, groupoidCompose_target]

/-- The unique possible image in H of an arrow translating x into y. -/
def gap (x y : T ⟶ 𝒫) (h : x ≫ reach f = y ≫ reach f) : T ⟶ H.arrows :=
  H.compose ((y ≫ q) ≫ H.inverse) (x ≫ q)
    (by rw [Category.assoc, H.source_inverse, Category.assoc, Category.assoc]; exact h.symm)

theorem translate_iff (l : T ⟶ D) (x y : T ⟶ 𝒫) (h : x ≫ reach f = y ≫ reach f)
    (hx : l ≫ u = x) (hy : (l ≫ k) ≫ G.target = y ≫ p) :
    l ≫ translate f = y ↔ (l ≫ k) ≫ f.mapArrows = gap f x y h := by
  have hs : (x ≫ q) ≫ H.source = ((l ≫ k) ≫ f.mapArrows) ≫ H.source := by
    rw [← hx, Category.assoc, ← pullback.condition, Category.assoc _ f.mapArrows, f.map_source,
      Category.assoc, Category.assoc, ← pullback.condition_assoc]
  have ht : (y ≫ q) ≫ H.source = ((l ≫ k) ≫ f.mapArrows) ≫ H.target := by
    rw [Category.assoc, ← pullback.condition, Category.assoc, f.map_target,
      ← Category.assoc, ← hy, Category.assoc]
  have e := triangle_iff _ _ _ hs ht (by rw [Category.assoc, Category.assoc]; exact h)
  have eq : (l ≫ translate f) ≫ q =
      H.compose (x ≫ q) (((l ≫ k) ≫ f.mapArrows) ≫ H.inverse)
        (by rw [Category.assoc _ H.inverse, H.target_inverse, hs]) := by
    rw [Category.assoc, translate_arrow, groupoidCompose_pre]
    apply groupoidCompose_arrow_eq
    · rw [← Category.assoc, hx]
    · simp only [Category.assoc]
  unfold gap
  rw [← e, ← eq]
  constructor
  · exact fun h => congrArg (· ≫ q) h
  · exact fun h => pullback.hom_ext (by rw [Category.assoc, translate_target,
      ← Category.assoc, hy]) h

/-- Pulling the transporter back along itself is represented by
the action of G, provided the original morphism is fully faithful. -/
theorem isPullback_reach (hf : ∀ W, (f.evaluation W).FullyFaithful) :
    IsPullback u (translate f) (reach f) (reach f) := by
  refine IsPullback.mk' (translate_reach f) ?_ ?_
  · intro W l m hu hv
    have h : (m ≫ u) ≫ reach f = (m ≫ translate f) ≫ reach f := by
      rw [Category.assoc, translate_reach, Category.assoc]
    have ht : (l ≫ k) ≫ G.target = (m ≫ translate f) ≫ p := by
      rw [← hv, Category.assoc, Category.assoc, translate_target]
    have ht' : (m ≫ k) ≫ G.target = (m ≫ translate f) ≫ p := by
      rw [Category.assoc, Category.assoc, translate_target]
    refine pullback.hom_ext hu (arrow_ext f hf ?_ (ht.trans ht'.symm) ?_)
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hu,
        Category.assoc, pullback.condition, Category.assoc]
    · exact ((translate_iff f l _ _ h hu ht).mp hv).trans
        ((translate_iff f m _ _ h rfl ht').mp rfl).symm
  · intro W x y h
    obtain ⟨z, ⟨hs, ht, hm⟩, _⟩ := lift_arrow f hf (x ≫ p) (y ≫ p) (gap f x y h)
      (by rw [gap, groupoidCompose_source, Category.assoc, ← pullback.condition, Category.assoc])
      (by rw [gap, groupoidCompose_target, Category.assoc, H.target_inverse,
        Category.assoc, ← pullback.condition, Category.assoc])
    let l := pullback.lift x z hs.symm
    have hu : l ≫ u = x := pullback.lift_fst _ _ _
    have hk : l ≫ k = z := pullback.lift_snd _ _ _
    exact ⟨l, hu, (translate_iff f l x y h hu (by rw [hk, ht])).mpr (by rw [hk, hm])⟩

/-- Smoothness after self-base-change. -/
theorem smooth_self_reach (hf : ∀ W, (f.evaluation W).FullyFaithful) [Smooth G.source.left] :
    Smooth (pullback.snd (reach f).left (reach f).left) := by
  have h := (isPullback_reach f hf).flip.map (Over.forget S)
  change IsPullback (translate f).left (u).left (reach f).left (reach f).left at h
  have : Smooth (u).left := MorphismProperty.of_isPullback (P := @Smooth)
    ((IsPullback.of_hasPullback p G.source).flip.map (Over.forget S)) (inferInstanceAs (Smooth G.source.left))
  rw [← h.isoPullback_inv_snd]
  infer_instance

end StackMHS.Descent.Groupoid
