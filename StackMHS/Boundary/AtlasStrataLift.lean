module

public import StackMHS.Descent.GroupoidMap

/-!
# Lifting the groupoid laws along a Cartesian source square

An arrow is determined by its projection and its source. Thus a unital
composition above a groupoid, compatible with the endpoint maps, already
satisfies every groupoid law. To invert an arrow, lift the inverse on
the base starting at its target. The left inverse law then identifies
the target of this lift.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Stacks.Groupoids

namespace StackMHS.Descent.Groupoid.Cartesian

universe u

variable {S : Scheme.{u}} {G : GroupoidScheme S} {U R : Over S}
  {p : U ⟶ G.objects} {q : R ⟶ G.arrows} {s t : R ⟶ U}
  (hs : IsPullback q s G.source p) (ht : q ≫ G.target = t ≫ p)

include hs ht in
theorem composable {T : Over S} {f g : T ⟶ R} (w : f ≫ s = g ≫ t) :
    (f ≫ q) ≫ G.source = (g ≫ q) ≫ G.target := by
  rw [Category.assoc, hs.w, ← Category.assoc, w, Category.assoc, Category.assoc, ht]

/-- Lift the inverse with the specified source. -/
def flipArrow : R ⟶ R :=
  hs.lift (q ≫ G.inverse) t (by rw [Category.assoc, G.source_inverse, ht])

@[reassoc] theorem flipArrow_proj : flipArrow hs ht ≫ q = q ≫ G.inverse :=
  hs.lift_fst ..

@[reassoc] theorem flipArrow_src : flipArrow hs ht ≫ s = t :=
  hs.lift_snd ..

variable {i : U ⟶ R} {c : pullback s t ⟶ R}
  (hi : i ≫ q = p ≫ G.identity)
  (his : i ≫ s = 𝟙 U) (hit : i ≫ t = 𝟙 U)
  (hc : ∀ (T : Over S) (f g : T ⟶ R) (w : f ≫ s = g ≫ t),
    (pullback.lift f g w ≫ c) ≫ q =
      pullback.lift (f ≫ q) (g ≫ q) (composable hs ht w) ≫ G.comp)
  (hcs : c ≫ s = pullback.snd s t ≫ s)
  (hct : c ≫ t = pullback.fst s t ≫ t)

include hs ht hi his hc hcs in
theorem flipArrow_left (T : Over S) (f : T ⟶ R) (w : (f ≫ flipArrow hs ht) ≫ s = f ≫ t) :
    pullback.lift (f ≫ flipArrow hs ht) f w ≫ c = f ≫ s ≫ i := by
  apply hs.hom_ext
  · rw [hc]
    refine Eq.trans ?_ ((G.left_inverse T (f ≫ q) (by
      simp only [Category.assoc, G.source_inverse])).trans ?_)
    · apply congrArg (· ≫ G.comp)
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, Category.assoc, flipArrow_proj]
      · rw [pullback.lift_snd, pullback.lift_snd]
    · simp only [Category.assoc, hi]
      rw [← Category.assoc q, hs.w, Category.assoc]
  · simp only [Category.assoc, hcs, pullback.lift_snd_assoc, his, Category.comp_id]

include hs ht hi his hit hc hcs hct in
theorem flipArrow_tgt : flipArrow hs ht ≫ t = s := by
  have h := congrArg (· ≫ t) (flipArrow_left hs ht hi his hc hcs R (𝟙 R) (by
    rw [Category.id_comp, Category.id_comp, flipArrow_src]))
  simp only [Category.assoc, hct, pullback.lift_fst_assoc, Category.id_comp] at h
  rw [h, hit, Category.comp_id]

/-- A composition and identity compatible with a groupoid under a source
pullback give a groupoid. The projection detects all equations of arrows
with common source. -/
def lift : GroupoidScheme S where
  objects := U
  arrows := R
  source := s
  target := t
  comp := c
  identity := i
  inverse := flipArrow hs ht
  source_identity := his
  target_identity := hit
  source_inverse := flipArrow_src hs ht
  target_inverse := flipArrow_tgt hs ht hi his hit hc hcs hct
  source_comp := hcs
  target_comp := hct
  left_identity T f w := by
    apply hs.hom_ext
    · rw [hc]
      refine Eq.trans ?_ (G.left_identity T (f ≫ q) (by
        simp only [Category.assoc, G.source_identity, Category.comp_id]))
      apply congrArg (· ≫ G.comp)
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, Category.assoc, hi]
        rw [← Category.assoc q, ht, Category.assoc]
      · rw [pullback.lift_snd, pullback.lift_snd]
    · simp only [Category.assoc, hcs, pullback.lift_snd_assoc]
  right_identity T f w := by
    apply hs.hom_ext
    · rw [hc]
      refine Eq.trans ?_ (G.right_identity T (f ≫ q) (by
        simp only [Category.assoc, G.target_identity, Category.comp_id]))
      apply congrArg (· ≫ G.comp)
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · simp only [pullback.lift_snd, Category.assoc, hi]
        rw [← Category.assoc q, hs.w, Category.assoc]
    · simp only [Category.assoc, hcs, pullback.lift_snd_assoc, his, Category.comp_id]
  left_inverse := flipArrow_left hs ht hi his hc hcs
  right_inverse T f w := by
    apply hs.hom_ext
    · rw [hc]
      refine Eq.trans ?_ ((G.right_inverse T (f ≫ q) (by
        simp only [Category.assoc, G.target_inverse])).trans ?_)
      · apply congrArg (· ≫ G.comp)
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · simp only [pullback.lift_snd, Category.assoc, flipArrow_proj]
      · simp only [Category.assoc, hi]
        rw [← Category.assoc q, ht, Category.assoc]
    · simp only [Category.assoc, hcs, pullback.lift_snd_assoc, flipArrow_src, his,
        Category.comp_id]
  assoc T f g h wfg wgh w₁ w₂ := by
    apply hs.hom_ext
    · rw [hc, hc T f _ w₂]
      refine Eq.trans ?_ ((G.assoc T (f ≫ q) (g ≫ q) (h ≫ q)
        (composable hs ht wfg) (composable hs ht wgh)
        (by rw [Category.assoc, G.source_comp, pullback.lift_snd_assoc]
            exact composable hs ht wgh)
        (by rw [Category.assoc _ G.comp, G.target_comp, pullback.lift_fst_assoc]
            exact composable hs ht wfg)).trans ?_)
      · apply congrArg (· ≫ G.comp)
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, hc]
        · rw [pullback.lift_snd, pullback.lift_snd]
      · apply congrArg (· ≫ G.comp)
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · rw [pullback.lift_snd, pullback.lift_snd, hc]
    · simp only [Category.assoc, hcs, pullback.lift_snd_assoc]

/-- The projection to the original groupoid. -/
def projection : GroupoidScheme.Hom (lift hs ht hi his hit hc hcs hct) G where
  mapObjects := p
  mapArrows := q
  map_source := hs.w
  map_target := ht
  map_identity := hi.symm
  map_comp T f g w _ := hc T f g w

end StackMHS.Descent.Groupoid.Cartesian
