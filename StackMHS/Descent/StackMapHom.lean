module

public import StackMHS.Descent.StackMapLink
public import StackMHS.Descent.GroupoidFactor
public import StacksFrontier.AlgebraicGeometry.Spaces.SitePullbackContainment

/-!
# Groupoid homomorphisms representing stack maps

Evaluate the action of a local representative on the universal arrow
of the source. Test the composition law on the scheme of composable
pairs, which belongs to the site by closure under fibre products.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X Y : BasedCategory.{v,w} (BigFppfOver B S hS)}
    {P : GroupoidPresentation B S hS X} {D : SchemePresentation P.groupoid}
    {Q : GroupoidPresentation B S hS Y} {E : SchemePresentation Q.groupoid}
    {T U W : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}

open Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace MapLink

variable {f : X ⥤ᵇ Y} {K : GroupoidScheme S} (a : GroupoidScheme.Hom K D.derealization)
    {hO : B.Contains K.objects.left} (hA : B.Contains K.arrows.left)
    {b : K.objects ⟶ E.derealization.objects}
    (e : MapLink f P D Q E hO a.mapObjects b)

/-- Transport the universal arrow between the two presentations. -/
def mapArrows : K.arrows ⟶ E.derealization.arrows :=
  e.image hA K.source K.target a.mapArrows a.map_source a.map_target

theorem map_source :
    e.mapArrows a hA ≫ E.derealization.source = K.source ≫ b :=
  e.image_source hA K.source K.target a.mapArrows a.map_source a.map_target

theorem map_target :
    e.mapArrows a hA ≫ E.derealization.target = K.target ≫ b :=
  e.image_target hA K.source K.target a.mapArrows a.map_source a.map_target

theorem map_arrow (hT : B.Contains T.left) (x y : T ⟶ K.objects)
    (r : T ⟶ K.arrows) (hs : r ≫ K.source = x) (ht : r ≫ K.target = y)
    (hs' : (r ≫ a.mapArrows) ≫ D.derealization.source = x ≫ a.mapObjects)
    (ht' : (r ≫ a.mapArrows) ≫ D.derealization.target = y ≫ a.mapObjects) :
    r ≫ e.mapArrows a hA = e.image hT x y (r ≫ a.mapArrows) hs' ht' :=
  (e.image_natural hT hA r K.source K.target a.mapArrows a.map_source a.map_target
    x y _ hs' ht' hs.symm ht.symm rfl).symm

theorem map_identity :
    b ≫ E.derealization.identity = K.identity ≫ e.mapArrows a hA := by
  have hs : (K.identity ≫ a.mapArrows) ≫ D.derealization.source =
      𝟙 _ ≫ a.mapObjects := by
    rw [Category.assoc, a.map_source, ← Category.assoc, K.source_identity]
  have ht : (K.identity ≫ a.mapArrows) ≫ D.derealization.target =
      𝟙 _ ≫ a.mapObjects := by
    rw [Category.assoc, a.map_target, ← Category.assoc, K.target_identity]
  exact ((e.map_arrow a hA hO (𝟙 _) (𝟙 _) K.identity K.source_identity K.target_identity hs ht).trans
    ((e.image_id hO (𝟙 _) _ hs ht (by rw [Category.id_comp, a.map_identity])).trans
      (by rw [Category.id_comp]))).symm

theorem map_comp_site (hT : B.Contains T.left) (r s : T ⟶ K.arrows)
    (w : r ≫ K.source = s ≫ K.target)
    (w' : (r ≫ e.mapArrows a hA) ≫ E.derealization.source =
      (s ≫ e.mapArrows a hA) ≫ E.derealization.target) :
    K.compose r s w ≫ e.mapArrows a hA =
      E.derealization.compose (r ≫ e.mapArrows a hA) (s ≫ e.mapArrows a hA) w' := by
  let x := s ≫ K.source
  let y := r ≫ K.source
  let z := r ≫ K.target
  let c := K.compose r s w
  have rs : (r ≫ a.mapArrows) ≫ D.derealization.source = y ≫ a.mapObjects := by
    rw [Category.assoc, a.map_source, ← Category.assoc]
  have rt : (r ≫ a.mapArrows) ≫ D.derealization.target = z ≫ a.mapObjects := by
    rw [Category.assoc, a.map_target, ← Category.assoc]
  have ss : (s ≫ a.mapArrows) ≫ D.derealization.source = x ≫ a.mapObjects := by
    rw [Category.assoc, a.map_source, ← Category.assoc]
  have st : (s ≫ a.mapArrows) ≫ D.derealization.target = y ≫ a.mapObjects := by
    rw [Category.assoc, a.map_target, ← Category.assoc, ← w]
  have cs : (c ≫ a.mapArrows) ≫ D.derealization.source = x ≫ a.mapObjects := by
    rw [Category.assoc, a.map_source, ← Category.assoc, groupoidCompose_source]
  have ct : (c ≫ a.mapArrows) ≫ D.derealization.target = z ≫ a.mapObjects := by
    rw [Category.assoc, a.map_target, ← Category.assoc, groupoidCompose_target]
  have er := e.map_arrow a hA hT y z r rfl rfl rs rt
  have es := e.map_arrow a hA hT x y s rfl w.symm ss st
  have ec := e.map_arrow a hA hT x z c (groupoidCompose_source _ _ _ _)
    (groupoidCompose_target _ _ _ _) cs ct
  refine ec.trans ((e.image_comp hT x y z _ _ _ rs rt ss st cs ct (rs.trans st.symm)
    (a.map_comp T r s w _) ?_).trans (groupoidCompose_arrow_eq _ _ _ _ _ _ er.symm es.symm))
  rw [image_source, image_target]

theorem map_comp (r s : T ⟶ K.arrows)
    (w : r ≫ K.source = s ≫ K.target)
    (w' : (r ≫ e.mapArrows a hA) ≫ E.derealization.source =
      (s ≫ e.mapArrows a hA) ≫ E.derealization.target) :
    K.compose r s w ≫ e.mapArrows a hA =
      E.derealization.compose (r ≫ e.mapArrows a hA) (s ≫ e.mapArrows a hA) w' := by
  let i := pullback.fst K.source K.target
  let j := pullback.snd K.source K.target
  let t := pullback.lift r s w
  have v : (i ≫ e.mapArrows a hA) ≫ E.derealization.source =
      (j ≫ e.mapArrows a hA) ≫ E.derealization.target := by
    rw [Category.assoc, map_source, Category.assoc, map_target, ← Category.assoc,
      pullback.condition, Category.assoc]
  have hc := e.map_comp_site a hA (B.contains_pullback_left _ _ hA hA)
    i j pullback.condition v
  have ht : t ≫ K.compose i j pullback.condition = K.compose r s w :=
    (groupoidCompose_pre _ _ _ _ _).trans (groupoidCompose_arrow_eq _ _ _ _ _ _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  rw [← ht, Category.assoc, hc, groupoidCompose_pre]
  exact groupoidCompose_arrow_eq _ _ _ _ _ _
    (by rw [← Category.assoc, show t ≫ i = r from pullback.lift_fst _ _ _])
    (by rw [← Category.assoc, show t ≫ j = s from pullback.lift_snd _ _ _])

/-- The morphism of groupoid schemes determined by a stack map and its lift. -/
def hom : GroupoidScheme.Hom K E.derealization where
  mapObjects := b
  mapArrows := e.mapArrows a hA
  map_source := e.map_source a hA
  map_target := e.map_target a hA
  map_identity := e.map_identity a hA
  map_comp _ := e.map_comp a hA

end MapLink

end StackMHS.Descent.AtlasPoints
