module

public import StackMHS.Duality.GermNaturalityAugmentation
public import StackMHS.Duality.GermNaturalityDescent
public import StackMHS.Duality.GermNerve
public import StackMHS.Geometry.ConstantNerve
public import StackMHS.Hodge.GroupoidRefinement

/-!
# The augmented nerve of the Čech groupoid

Use the nerve of the Stacks groupoid itself. Its augmentation is obtained
by projecting to the identity Čech groupoid, then identifying the latter
nerve with a constant simplicial object. A smooth surjection suffices for
cohomological descent, and an étale surjection for descent of germ cochains.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.Groupoids
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality.Cech

section

variable {S : Scheme.{0}} {V Y V' Y' : SFT S}

abbrev over (p : V ⟶ Y) : Over.mk V.π ⟶ Over.mk Y.π := Over.homMk p.hom p.over

local instance sft (X : SFT S) : IsSFT (Over.mk X.π).hom := X.sft

variable (p : V ⟶ Y) (q : V' ⟶ Y') (a : V ⟶ V') (b : Y ⟶ Y') (w : p ≫ b = a ≫ q)

abbrev G := (Presentation.cech (over p)).groupoid

abbrev map : GroupoidScheme.Hom (G p) (G q) :=
  Presentation.Cech.map (over p) (over q) (over a) (over b)
    (Over.OverMorphism.ext (congrArg SFT.Hom.hom w))

abbrev projection : GroupoidScheme.Hom (G p) (Presentation.scheme Y).groupoid :=
  Presentation.hom (Presentation.cechProjection (over p))

abbrev augmented : SimplicialObject.Augmented (SFT S) where
  left := nerve (G p)
  right := Y
  hom := nerveMap (projection p) ≫ (Presentation.schemeNerveIso Y).inv

theorem strings_zero (Y : SFT S) :
    (Presentation.schemeNerveIso Y).inv.app (op ⦋0⦌) =
      (objectsIso (Presentation.scheme Y).groupoid).hom := by
  let e := Presentation.schemeNerveIso Y
  apply (cancel_epi (e.hom.app (op ⦋0⦌))).mp
  rw [Iso.hom_inv_id_app]
  change 𝟙 Y = ((objectsIso _).inv ≫
    (nerve (Presentation.scheme Y).groupoid).map (collapse ⦋0⦌).op) ≫ _
  erw [show collapse ⦋0⦌ = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Iso.inv_hom_id]
  rfl

theorem vertex_eq :
    (augmented p).hom.app (op ⦋0⦌) = (objectsIso (G p)).hom ≫ p := by
  change (nerveMap (projection p)).app (op ⦋0⦌) ≫
    (Presentation.schemeNerveIso Y).inv.app (op ⦋0⦌) = _
  rw [strings_zero]
  exact nerveMap_objects (projection p)

theorem comm_augmentation :
    nerveMap (map p q a b w) ≫ (augmented q).hom =
      (augmented p).hom ≫ (SimplicialObject.const _).map b := by
  have ext : ∀ (X : SimplicialObject (SFT S))
      (f g : X ⟶ (SimplicialObject.const _).obj Y'), f.app (op ⦋0⦌) = g.app (op ⦋0⦌) → f = g := by
    intro X f g h
    ext1 j
    let r := (SimplexCategory.const ⦋0⦌ j.unop 0).op
    have h' := (f.naturality r).symm
    rw [h, g.naturality] at h'
    exact (Category.comp_id _).symm.trans (h'.trans (Category.comp_id _))
  apply ext
  change (nerveMap (map p q a b w)).app (op ⦋0⦌) ≫ (augmented q).hom.app (op ⦋0⦌) =
    (augmented p).hom.app (op ⦋0⦌) ≫ b
  erw [vertex_eq, vertex_eq, nerveMap_objects_assoc, Category.assoc]
  exact congrArg ((objectsIso (G p)).hom ≫ ·) w.symm

def augmentedMap : augmented p ⟶ augmented q where
  left := nerveMap (map p q a b w)
  right := b
  w := comm_augmentation p q a b w

def toConst : augmented p ⟶ SimplicialObject.Augmented.const.obj Y where
  left := (augmented p).hom
  right := 𝟙 _
  w := by
    change (augmented p).hom ≫ 𝟙 _ = (augmented p).hom ≫ (SimplicialObject.const _).map (𝟙 Y)
    rw [CategoryTheory.Functor.map_id]

theorem kernel_square : IsPullback (source (G p)) (target (G p)) p p := by
  let u := over p
  have hp := (IsPullback.of_hasPullback u u).flip
  exact SFT.isPullback_of_hom (hp.map (Over.forget S))

end

section

variable {K : Type} [Field K] (t : K →+* ℂ) (i : ℤ) {V Y : SchFT K}
    (p : V ⟶ Y) [Smooth p.hom] [Surjective p.hom]

theorem isIso_augmentationMap : IsIso (augmentationMap t i (augmented p)) := by
  have h₁ : IsIso ((simplicialFunctor t i).map (nerveMap (projection p)).op) := by
    have : Smooth (projection p).mapObjects.left := inferInstanceAs (Smooth p.hom)
    have : Surjective (projection p).mapObjects.left := inferInstanceAs (Surjective p.hom)
    exact GroupoidBetti.isIso_pull t i (projection p) (Presentation.Cech.fullyFaithful _)
  have h₂ : IsIso ((simplicialFunctor t i).map (toConst p).left.op) := by
    change IsIso ((simplicialFunctor t i).map
      (nerveMap (projection p) ≫ (Presentation.schemeNerveIso Y).inv).op)
    rw [op_comp, Functor.map_comp]
    infer_instance
  have h₃ : IsIso (augmentationMap t i (SimplicialObject.Augmented.const.obj Y)) :=
    (splitDescentIso t i _ (SimplicialObject.Augmented.ExtraDegeneracy.const _)).isIso_hom
  have e := augmentationMap_natural t i (toConst p)
  change _ = (schemeFunctor t i).map (𝟙 Y).op ≫ _ at e
  erw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at e
  rw [← e]
  exact (asIso (augmentationMap t i (SimplicialObject.Augmented.const.obj Y)) ≪≫
    asIso ((simplicialFunctor t i).map (toConst p).left.op)).isIso_hom

end

variable {S : Scheme.{0}} (s : S.pt ℂ) {V Y : SFT S} (p : V ⟶ Y)

theorem vertex_an :
    vertex s (augmented p) = (p.an s).comp ((objectsIso (G p)).hom.an s) := by
  unfold vertex
  erw [vertex_eq, SFT.comp_an]
  rfl

theorem comm :
    (vertex s (augmented p)).comp (drop s (nerve (G p)) 0) =
      (vertex s (augmented p)).comp (tip s (nerve (G p))) := by
  rw [vertex_an]
  apply ContinuousMap.ext
  intro e
  change p.an s (objHomeo (G p) s (drop _ _ _ e)) = p.an s (objHomeo (G p) s (tip _ _ e))
  rw [objHomeo_drop, objHomeo_tip]
  exact DFunLike.congr_fun (SFT.an_comm s (kernel_square p).w) _

theorem lifts (x y : level s (nerve (G p)) 0)
    (h : vertex s (augmented p) x = vertex s (augmented p) y) :
    ∃ r, drop s (nerve (G p)) 0 r = x ∧ tip s (nerve (G p)) r = y := by
  rw [vertex_an] at h
  obtain ⟨r,he,hf⟩ := (FiniteTransfer.cart s (kernel_square p) (objHomeo _ s y)
    (objHomeo _ s x) h).exists
  refine ⟨(arrHomeo (G p) s).symm r, (objHomeo (G p) s).injective ?_,
    (objHomeo (G p) s).injective ?_⟩
  · rw [objHomeo_drop, Homeomorph.apply_symm_apply]
    exact he
  · rw [objHomeo_tip, Homeomorph.apply_symm_apply]
    exact hf

theorem vertex_surj [Surjective p.hom] : Function.Surjective (vertex s (augmented p)) := by
  rw [vertex_an]
  exact (SchemeDescent.an_surjective s p).comp (objHomeo (G p) s).surjective

theorem vertex_localHomeo [Etale p.hom] : IsLocalHomeomorph (vertex s (augmented p)) := by
  rw [vertex_an]
  exact (p.hom.isLocalHomeomorph_an (s := s) p.over).comp
    (objHomeo (G p) s).isLocalHomeomorph

theorem drop_localHomeo [Etale p.hom] : IsLocalHomeomorph (drop s (nerve (G p)) 0) := by
  have : Etale (source (G p)).hom :=
    MorphismProperty.of_isPullback (P := @Etale) (SFT.isPullback_hom (kernel_square p).flip)
      (inferInstanceAs (Etale p.hom))
  exact (nerve_faces _).localHomeo s 0

end StackMHS.Betti.GermSum.Naturality.Cech
