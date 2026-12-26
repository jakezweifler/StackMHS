module

public import StackMHS.Descent.GroupoidHomotopy

/-!
# Morita invariance of groupoid nerve cohomology

For a fully faithful morphism F, smooth essential surjectivity is the
condition that pairs (x, h) with h an arrow of H starting at F(x) map
smoothly and surjectively to the objects of H by the target map. Pull
back G to these pairs. The projection to G has a section on objects by
identity arrows. Conjugating the composite to H by h makes its object
map the smooth surjection. This proves invariance by the ordinary
pullback along F, with no smoothness assumption on F itself.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme (Restriction restrict)
open AlgebraicGeometry.GroupoidScheme.Hom (comp)

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)

/-- The target map from pairs (x, h : F(x) ⟶ y) to y. -/
def reach : pullback f.mapObjects H.source ⟶ H.objects :=
  pullback.snd f.mapObjects H.source ≫ H.target

variable (X : Restriction G (pullback.fst f.mapObjects H.source))

/-- Identity arrows split the projection onto objects of G. -/
def identitySection : G.objects ⟶ X.groupoid.objects :=
  pullback.lift (𝟙 _) (f.mapObjects ≫ H.identity)
    (by rw [Category.assoc, H.source_identity, Category.comp_id, Category.id_comp]) ≫
    eqToHom X.objects_eq.symm

theorem identitySection_mapObjects :
    identitySection f X ≫ X.hom.mapObjects = 𝟙 _ := by
  rw [identitySection, X.mapObjects_eq]
  simp

/-- The universal arrow h over the new object scheme. -/
def transporter : X.groupoid.objects ⟶ H.arrows :=
  eqToHom X.objects_eq ≫ pullback.snd f.mapObjects H.source

theorem transporter_source :
    transporter f X ≫ H.source = (comp X.hom f).mapObjects := by
  change transporter f X ≫ H.source = X.hom.mapObjects ≫ f.mapObjects
  rw [transporter, Category.assoc, ← pullback.condition, X.mapObjects_eq, Category.assoc]

/-- Second projection from the common refinement to H. -/
def project : GroupoidScheme.Hom X.groupoid H :=
  conjugate (comp X.hom f) (transporter f X) (transporter_source f X)

theorem project_mapObjects : (project f X).mapObjects = eqToHom X.objects_eq ≫ reach f :=
  Category.assoc _ _ _

theorem project_smooth [Smooth (reach f).left] : Smooth (project f X).mapObjects.left := by
  have : IsIso (eqToHom X.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom X.objects_eq)))
  rw [project_mapObjects, Over.comp_left]
  infer_instance

theorem project_surjective [Surjective (reach f).left] :
    Surjective (project f X).mapObjects.left := by
  have : IsIso (eqToHom X.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom X.objects_eq)))
  rw [project_mapObjects, Over.comp_left]
  infer_instance

/-- Full faithfulness of the second projection. -/
def projectFullyFaithful (hf : ∀ T, (f.evaluation T).FullyFaithful) (T : Over S) :
    ((project f X).evaluation T).FullyFaithful :=
  conjugateFullyFaithful _ _ _ (compFullyFaithful X.hom f (restrictionFullyFaithful X) hf) T

/-- The second projection is naturally isomorphic to the composite. -/
def projectTwoIso : TwoIso (comp X.hom f) (project f X) :=
  conjugateTwoIso _ _ _

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- Morita invariance over any coefficient ring, by the ordinary
pullback of cohomology on groupoid nerves. -/
theorem bijective_of_morita (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)
    (hf : ∀ T, (f.evaluation T).FullyFaithful)
    [Smooth (reach f).left] [Surjective (reach f).left] :
    Function.Bijective (SimplicialBetti.pullB s R a (nerveMap f)) := by
  have := isSFT_pullback (IsPullback.of_hasPullback f.mapObjects H.source)
  let Y := restrict G (pullback.fst f.mapObjects H.source)
  have hp := bijective_nerveMap_of_section Y.hom s R a (restrictionFullyFaithful Y)
    (identitySection f Y) (identitySection_mapObjects f Y)
  have := project_smooth f Y
  have := project_surjective f Y
  have hq := bijective_nerveMap (project f Y) s R a (projectFullyFaithful f Y hf)
  rw [← pullB_eq_of_twoIso s R a (projectTwoIso f Y),
    nerveMap_comp Y.hom f _ rfl rfl, SimplicialBetti.pullB, SimplicialBetti.pullS_comp] at hq
  exact (hp.of_comp_iff' (SimplicialBetti.pullB s R a (nerveMap f))).mp hq

end StackMHS.Descent.Groupoid
