module

public import StackMHS.Geometry.ActionGroupoidMapPair
public import StackMHS.Geometry.ActionSource
public import StackMHS.Descent.GroupoidArrowLift
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse

/-!
# Invariant subschemes of finite action groupoids

For an equivariant map with the same acting group on both sides, the square
of sources is cartesian. The inverse in the groupoid gives the same result
for targets. In particular a closed equivariant immersion gives an invariant
ideal, scheme-theoretically. For monomorphisms these squares also imply full
faithfulness on all test schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open CartesianMonoidalCategory StackMHS.Descent.Groupoid
open scoped CategoryTheory.MonoidalCategory

namespace StackMHS.FiniteAction

variable {S : Scheme.{0}} {G : Type} [Group G] {X Y : SFT S}
    (a : G →* End X) (b : G →* End Y) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b g).asHom)

private theorem mapArrows_fst :
    mapArrows a b (MonoidHom.id G) f ≫ fst (constantGroupSchemeObj G S) (base Y) =
      fst (constantGroupSchemeObj G S) (base X) := by
  apply leg_ext (a := a)
  intro g
  refine (leg_mapArrows_assoc a b (MonoidHom.id G) f g
    (fst (constantGroupSchemeObj G S) (base Y))).trans ?_
  change over f ≫ constantGroupSchemeLeg (base Y) g ≫ fst _ _ =
    constantGroupSchemeLeg (base X) g ≫ fst _ _
  simp [constantGroupSchemeLeg]

private theorem source_square {H U V : Over S} (p : H ⊗ U ⟶ H ⊗ V) (j : U ⟶ V)
    (hp : p ≫ fst H V = fst H U) (hj : p ≫ snd H V = snd H U ≫ j) :
    IsPullback p (snd H U) (snd H V) j := by
  refine IsPullback.mk' hj ?_ ?_
  · intro T u v h k
    apply CartesianMonoidalCategory.hom_ext
    · rw [← hp, ← Category.assoc, h, Category.assoc]
    · exact k
  · intro T u v h
    refine ⟨lift (u ≫ fst H V) v, ?_, lift_snd ..⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hp, lift_fst]
    · rw [Category.assoc, hj, lift_snd_assoc, h]

/-- Base change along an equivariant map preserves the entire source fibre. -/
theorem mapArrows_pullback :
    IsPullback (mapArrows a b (MonoidHom.id G) f) (groupoid a).source
      (groupoid b).source (over f) :=
  source_square (H := constantGroupSchemeObj G S) (mapArrows a b (MonoidHom.id G) f)
    (over f) (mapArrows_fst a b f) (mapArrows_source a b _ f)

include e in
theorem mapArrows_target_pullback :
    IsPullback (mapArrows a b (MonoidHom.id G) f).left (groupoid a).target.left
      (groupoid b).target.left f.hom := by
  have := groupoidInverse_left_isIso (groupoid a)
  have := groupoidInverse_left_isIso (groupoid b)
  refine ((mapArrows_pullback a b f).map (Over.forget S)).of_iso'
    (asIso (groupoid a).inverse.left) (asIso (groupoid b).inverse.left)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact congrArg Over.Hom.left (groupoidHom_map_inverse (hom a b (MonoidHom.id G) f e)).symm
  · exact (congrArg Over.Hom.left (groupoid a).source_inverse).trans (Category.comp_id _).symm
  · exact (congrArg Over.Hom.left (groupoid b).source_inverse).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem pullback_ker {Z W : Scheme.{0}} {g : W ⟶ Z} {u : W ⟶ X.X}
    {v : Z ⟶ Y.X} [IsClosedImmersion f.hom] (h : IsPullback g u v f.hom) :
    f.hom.ker.comap v = g.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom, h.isoPullback_hom_fst]

include e in
/-- Invariance of the ideal of an equivariant closed immersion. -/
theorem invariant_ker [IsClosedImmersion f.hom] :
    IsInvariantClosedSubscheme (groupoid b) f.hom.ker :=
  (pullback_ker f (mapArrows_target_pullback a b f e)).trans
    (pullback_ker f ((mapArrows_pullback a b f).map (Over.forget S))).symm

end StackMHS.FiniteAction

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {P Q : GroupoidScheme S} (u : GroupoidScheme.Hom P Q)

/-- A source-cartesian homomorphism monic on objects is fully faithful. -/
def fullyFaithfulOfSource [Mono u.mapObjects]
    (h : IsPullback u.mapArrows P.source Q.source u.mapObjects) (T : Over S) :
    (u.evaluation T).FullyFaithful := by
  apply fullyFaithful_of_uniqueLiftAt
  intro x y k hs ht
  refine ⟨h.lift k x hs, ⟨h.lift_snd .., ?_, h.lift_fst ..⟩, ?_⟩
  · apply (cancel_mono u.mapObjects).mp
    rw [Category.assoc, ← u.map_target, ← Category.assoc, h.lift_fst, ht]
  · rintro v ⟨vs, _, va⟩
    apply h.hom_ext
    · rw [h.lift_fst, va]
    · rw [h.lift_snd, vs]

end StackMHS.Descent.Groupoid

namespace StackMHS.Presentation

variable {S : Scheme.{0}} {P Q R : Presentation S} (u : P ⟶ R) (v : Q ⟶ R)
    (hu : ∀ T, ((hom u).evaluation T).FullyFaithful)
    (hv : ∀ T, ((hom v).evaluation T).FullyFaithful)
    (e : P.groupoid.objects ≅ Q.groupoid.objects)
    (h : e.hom ≫ (hom v).mapObjects = (hom u).mapObjects)

include hu hv h in
/-- Two fully faithful embeddings with isomorphic schemes of objects
over the ambient scheme determine isomorphic presentations. -/
theorem exists_iso_of_embeddings : ∃ i : P ≅ Q, i.hom ≫ v = u := by
  obtain ⟨f, ⟨fo, fa⟩, _⟩ := lift_hom (hom v) hv (hom u) e.hom h
  obtain ⟨g, ⟨go, ga⟩, _⟩ := lift_hom (hom u) hu (hom v) e.inv
    (by rw [← h, Iso.inv_hom_id_assoc])
  refine ⟨⟨f, g, ?_, ?_⟩, CartesianOver.groupoidHom_ext _ _ (fo ▸ h) fa⟩
  · apply (lift_hom (hom u) hu (hom u) (𝟙 _) (Category.id_comp _)).unique
    · change f.mapObjects ≫ g.mapObjects = 𝟙 _ ∧
        (f.mapArrows ≫ g.mapArrows) ≫ (hom u).mapArrows = (hom u).mapArrows
      rw [fo, go, Iso.hom_inv_id, Category.assoc, ga, fa]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, Category.id_comp _⟩
  · apply (lift_hom (hom v) hv (hom v) (𝟙 _) (Category.id_comp _)).unique
    · change g.mapObjects ≫ f.mapObjects = 𝟙 _ ∧
        (g.mapArrows ≫ f.mapArrows) ≫ (hom v).mapArrows = (hom v).mapArrows
      rw [fo, go, Iso.inv_hom_id, Category.assoc, fa, ga]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, Category.id_comp _⟩

end StackMHS.Presentation
