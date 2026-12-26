module

public import StackMHS.Descent.StackMapHom
public import StackMHS.Descent.AtlasSquare

/-!
# Squares over maps between stack presentations

Naturality on restrictions and vertical arrows controls local
representatives of a fixed map of stacks. Composing two such squares
over the same map in opposite directions yields an ordinary square
in the target, without inverting any stack map.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X Y Z : BasedCategory.{v,w} (BigFppfOver B S hS)}
    {P : GroupoidPresentation B S hS X} {D : SchemePresentation P.groupoid}
    {Q : GroupoidPresentation B S hS Y} {E : SchemePresentation Q.groupoid}
    {T U W : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hW : B.Contains W.left}

open Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme.Hom (comp)
open StackMHS.Descent.Groupoid

variable {f : X ⥤ᵇ Y} {K L : GroupoidScheme S}
    {a : GroupoidScheme.Hom K D.derealization}
    {b : GroupoidScheme.Hom K E.derealization}

/-- A span of groupoid morphisms representing a map of stacks,
natural on scheme-valued points. -/
structure MapSquare (f : X ⥤ᵇ Y)
    (P : GroupoidPresentation B S hS X) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS Y) (E : SchemePresentation Q.groupoid)
    (a : GroupoidScheme.Hom K D.derealization) (b : GroupoidScheme.Hom K E.derealization) where
  app : ∀ {T : Over S} (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects},
    u = x ≫ a.mapObjects → v = x ≫ b.mapObjects → (f.obj (pt P D hT u) ≅ pt Q E hT v)
  isOver : ∀ {T : Over S} (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b.mapObjects),
    Y.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (app hT x hu hv).hom
  restriction : ∀ {T U : Over S} (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (x : T ⟶ K.objects) (y : U ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    {u' : U ⟶ D.derealization.objects} {v' : U ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b.mapObjects)
    (hu' : u' = y ≫ a.mapObjects) (hv' : v' = y ≫ b.mapObjects)
    (_ : x = g ≫ y) (h : u = g ≫ u') (k : v = g ≫ v'),
    (app hT x hu hv).hom ≫ res Q E hT hU g k =
      f.map (res P D hT hU g h) ≫ (app hU y hu' hv').hom
  vertical : ∀ {T : Over S} (hT : B.Contains T.left)
    (x y : T ⟶ K.objects) (r : T ⟶ K.arrows)
    {u u' : T ⟶ D.derealization.objects} {v v' : T ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b.mapObjects)
    (hu' : u' = y ≫ a.mapObjects) (hv' : v' = y ≫ b.mapObjects)
    (_ : r ≫ K.source = x) (_ : r ≫ K.target = y)
    {m : T ⟶ D.derealization.arrows} {n : T ⟶ E.derealization.arrows}
    (_ : m = r ≫ a.mapArrows) (_ : n = r ≫ b.mapArrows)
    (ms : m ≫ D.derealization.source = u) (mt : m ≫ D.derealization.target = u')
    (ns : n ≫ E.derealization.source = v) (nt : n ≫ E.derealization.target = v'),
    (app hT x hu hv).hom ≫ vert Q E hT n ns nt =
      f.map (vert P D hT m ms mt) ≫ (app hT y hu' hv').hom

attribute [instance] MapSquare.isOver

namespace MapLink

attribute [local implicit_reducible] hom

variable (a : GroupoidScheme.Hom K D.derealization)
    {hO : B.Contains K.objects.left} (hA : B.Contains K.arrows.left)
    {b : K.objects ⟶ E.derealization.objects}
    (e : MapLink f P D Q E hO a.mapObjects b)

def atPoint (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b) :
    f.obj (pt P D hT u) ≅ pt Q E hT v :=
  eqToIso (congrArg (fun y => f.obj (pt P D hT y)) hu) ≪≫ asIso (e.component hT x) ≪≫
    eqToIso (congrArg (pt Q E hT) hv.symm)

/-- The universal-arrow construction represents the stack map. -/
def square : MapSquare f P D Q E a (e.hom a hA) where
  app hT x _ _ hu hv := e.atPoint a hT x hu hv
  isOver := by
    intro T hT x u v hu hv
    change v = x ≫ b at hv
    subst hu hv
    simpa only [atPoint, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
      Category.comp_id, asIso_hom] using e.component_lift hT x
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    change v = x ≫ b at hv
    change v' = y ≫ b at hv'
    subst hu hv hu' hv'
    simp only [atPoint, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
      Category.comp_id, asIso_hom]
    exact e.component_natural hT hU g x y h
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    change v = x ≫ b at hv
    change v' = y ≫ b at hv'
    change n = r ≫ e.mapArrows a hA at hn
    subst hu hv hu' hv' hm hn
    simp only [atPoint, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
      Category.comp_id, asIso_hom]
    have hm := e.map_arrow a hA hT x y r hs ht ms mt
    have he := vert_unique Q E (e.move hT x y _ ms mt) _ ns nt hm.symm
    rw [he]
    exact e.move_fac hT x y _ ms mt

end MapLink

namespace MapSquare

variable (e : MapSquare f P D Q E a b)

/-- A square pulled back along a groupoid morphism. -/
def precomp (g₀ : GroupoidScheme.Hom L K) :
    MapSquare f P D Q E (comp g₀ a) (comp g₀ b) where
  app hT x _ _ hu hv := e.app hT (x ≫ g₀.mapObjects)
    (hu.trans (Category.assoc _ _ _).symm) (hv.trans (Category.assoc _ _ _).symm)
  isOver := by
    intro T hT x u v hu hv
    exact e.isOver _ _ _ _
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    exact e.restriction hT hU g _ _ _ _ _ _ (by rw [h, Category.assoc]) k l
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    refine e.vertical hT _ _ (r ≫ g₀.mapArrows) _ _ _ _ ?_ ?_
      (hm.trans (Category.assoc _ _ _).symm) (hn.trans (Category.assoc _ _ _).symm)
      ms mt ns nt
    · rw [Category.assoc, g₀.map_source, ← Category.assoc, hs]
    · rw [Category.assoc, g₀.map_target, ← Category.assoc, ht]

/-- Two lifts over the same left leg differ by a square in the target. -/
def compare {b' : GroupoidScheme.Hom K E.derealization}
    (d : MapSquare f P D Q E a b') : Square Q E Q E b b' where
  app hT x _ _ hu hv := (e.app hT x rfl hu).symm ≪≫ d.app hT x rfl hv
  isOver := by
    intro T hT x u v hu hv
    have := IsHomLift.lift_id_inv Y.p (schemeSiteObject B hS hT) (e.app hT x rfl hu)
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    have m : x ≫ a.mapObjects = g ≫ y ≫ a.mapObjects := by rw [h, Category.assoc]
    apply (cancel_epi (e.app hT x rfl hu).hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [d.restriction hT hU g x y rfl hv rfl hv' h m l, ← Category.assoc,
      e.restriction hT hU g x y rfl hu rfl hu' h m k, Category.assoc, Iso.hom_inv_id_assoc]
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    have rs : (r ≫ a.mapArrows) ≫ D.derealization.source = x ≫ a.mapObjects := by
      rw [Category.assoc, a.map_source, ← Category.assoc, hs]
    have rt : (r ≫ a.mapArrows) ≫ D.derealization.target = y ≫ a.mapObjects := by
      rw [Category.assoc, a.map_target, ← Category.assoc, ht]
    apply (cancel_epi (e.app hT x rfl hu).hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [d.vertical hT x y r rfl hv rfl hv' hs ht rfl hn rs rt ns nt, ← Category.assoc,
      e.vertical hT x y r rfl hu rfl hu' hs ht rfl hm rs rt ms mt, Category.assoc,
      Iso.hom_inv_id_assoc]

attribute [local implicit_reducible] BasedFunctor.comp

/-- Compose squares over two composable based functors. -/
def trans {g : Y ⥤ᵇ Z} {R : GroupoidPresentation B S hS Z} {F : SchemePresentation R.groupoid}
    {c : GroupoidScheme.Hom K F.derealization} (d : MapSquare g Q E R F b c) :
    MapSquare (BasedFunctor.comp f g) P D R F a c where
  app hT x _ _ hu hv := g.toFunctor.mapIso (e.app hT x hu rfl) ≪≫ d.app hT x rfl hv
  isOver := by
    intro T hT x u v hu hv
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    infer_instance
  restriction := by
    intro T U hT hU k x y u v u' v' hu hv hu' hv' h h₁ h₂
    have m : x ≫ b.mapObjects = k ≫ y ≫ b.mapObjects := by rw [h, Category.assoc]
    rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Category.assoc,
      d.restriction hT hU k x y rfl hv rfl hv' h m h₂, ← Category.assoc, ← Functor.map_comp,
      e.restriction hT hU k x y hu rfl hu' rfl h h₁ m, Functor.map_comp, Category.assoc]
    rfl
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    have rs : (r ≫ b.mapArrows) ≫ E.derealization.source = x ≫ b.mapObjects := by
      rw [Category.assoc, b.map_source, ← Category.assoc, hs]
    have rt : (r ≫ b.mapArrows) ≫ E.derealization.target = y ≫ b.mapObjects := by
      rw [Category.assoc, b.map_target, ← Category.assoc, ht]
    rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Category.assoc,
      d.vertical hT x y r rfl hv rfl hv' hs ht rfl hn rs rt ns nt, ← Category.assoc,
      ← Functor.map_comp, e.vertical hT x y r hu rfl hu' rfl hs ht hm rfl ms mt rs rt,
      Functor.map_comp, Category.assoc]
    rfl

/-- Replacing a based functor by a 2-isomorphic one does not require
changing either leg of the span. -/
def ofIso {g : X ⥤ᵇ Y} (i : g.toFunctor ≅ f.toFunctor)
    (hi : ∀ x, Y.p.IsHomLift (𝟙 (X.p.obj x)) (i.hom.app x)) :
    MapSquare g P D Q E a b where
  app hT x u _ hu hv := i.app (pt P D hT u) ≪≫ e.app hT x hu hv
  isOver := by
    intro T hT x u v hu hv
    have hh := hi (pt P D hT u)
    rw [pt_base] at hh
    simp only [Iso.trans_hom, Iso.app_hom]
    infer_instance
  restriction := by
    intro T U hT hU k x y u v u' v' hu hv hu' hv' h h₁ h₂
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Category.assoc,
      e.restriction hT hU k x y hu hv hu' hv' h h₁ h₂, ← Category.assoc,
      ← i.hom.naturality, Category.assoc]
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Category.assoc,
      e.vertical hT x y r hu hv hu' hv' hs ht hm hn ms mt ns nt, ← Category.assoc,
      ← i.hom.naturality, Category.assoc]

/-- Every comparison of charts represents the identity map of the stack. -/
def ofSquare {R : GroupoidPresentation B S hS X} {F : SchemePresentation R.groupoid}
    {c : GroupoidScheme.Hom K F.derealization} (d : Square P D R F a c) :
    MapSquare (BasedFunctor.id X) P D R F a c where
  app := d.app
  isOver := d.isOver
  restriction := d.restriction
  vertical := d.vertical

end MapSquare

end StackMHS.Descent.AtlasPoints
