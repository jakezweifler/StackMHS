module

public import StacksFrontier.AlgebraicGeometry.Groupoids.More.IteratedRestriction

/-!
# Testing full faithfulness on two schemes

A big fppf site may not contain all schemes in the ambient slice.
Uniqueness of arrow lifts on the original arrow scheme and existence
on the arrow scheme of the restriction suffice to recover full
faithfulness on all schemes, by the two universal arrows.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme
open Stacks.Groupoids.GroupoidScheme (EvaluationHom)

universe u

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)

/-- A fully faithful morphism has unique lifts of arrows when the two
endpoints are specified. -/
def UniqueLiftAt (T : Over S) : Prop :=
  ∀ (x y : T ⟶ G.objects) (k : T ⟶ H.arrows),
    k ≫ H.source = x ≫ f.mapObjects → k ≫ H.target = y ≫ f.mapObjects →
    ∃! p : T ⟶ G.arrows, p ≫ G.source = x ∧ p ≫ G.target = y ∧ p ≫ f.mapArrows = k

/-- Extend the lifting criterion to any test scheme. -/
theorem uniqueLiftAt_of_two
    (hG : UniqueLiftAt f G.arrows) (hH : UniqueLiftAt f (restrictionArrows H f.mapObjects))
    (T : Over S) : UniqueLiftAt f T := by
  obtain ⟨r, ⟨hs, ht, he⟩, _⟩ := hH (restrictionSource H f.mapObjects)
    (restrictionTarget H f.mapObjects) (restrictionArrowsToArrows H f.mapObjects)
    (restriction_condition H f.mapObjects).symm (restriction_condition' H f.mapObjects)
  let i := restrictionArrowsLift f.mapObjects G.source G.target f.mapArrows
    f.map_source.symm f.map_target.symm
  have ir : i ≫ r = 𝟙 G.arrows := by
    apply (hG G.source G.target f.mapArrows f.map_source f.map_target).unique
    · simp [i, hs, ht, he]
    · simp
  intro x y k ks kt
  let j := restrictionArrowsLift f.mapObjects x y k ks.symm kt.symm
  refine ⟨j ≫ r, ?_, ?_⟩
  · simp [j, hs, ht, he]
  · rintro z ⟨zs, zt, ze⟩
    have hz : z ≫ i = j := by
      apply restriction_hom_ext H f.mapObjects <;> simp [i, j, zs, zt, ze]
    rw [← hz, Category.assoc, ir, Category.comp_id]

/-- Full faithfulness of the induced functor, recovered from arrow lifts. -/
def fullyFaithful_of_uniqueLiftAt (T : Over S) (h : UniqueLiftAt f T) :
    (f.evaluation T).FullyFaithful where
  preimage {x y} a :=
    let e := (h x y a.arrow a.source_eq a.target_eq).exists
    ⟨e.choose, e.choose_spec.1, e.choose_spec.2.1⟩
  map_preimage {x y} a :=
    EvaluationHom.ext (h x y a.arrow a.source_eq a.target_eq).exists.choose_spec.2.2
  preimage_map {x y} a :=
    EvaluationHom.ext ((h x y (a.arrow ≫ f.mapArrows)
      ((f.evaluation T).map a).source_eq ((f.evaluation T).map a).target_eq).unique
        (h x y (a.arrow ≫ f.mapArrows)
          ((f.evaluation T).map a).source_eq ((f.evaluation T).map a).target_eq).exists.choose_spec ⟨a.source_eq, a.target_eq, rfl⟩)

end StackMHS.Descent.Groupoid
