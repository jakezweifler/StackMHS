module

public import StackMHS.Descent.AtlasComparison
public import StackMHS.Descent.GroupoidTwoIso

/-!
# Commutative squares of atlas maps

Two groupoid morphisms into presentations of the same stack can be
compared in the stack by a 2-isomorphism. We express its naturality
on restrictions and vertical arrows, allowing arbitrary representatives
of the endpoints. The universal-arrow construction gives such a square.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : BasedCategory.{v,w} (BigFppfOver B S hS)}
    {P : GroupoidPresentation B S hS X} {D : SchemePresentation P.groupoid}
    {Q : GroupoidPresentation B S hS X} {E : SchemePresentation Q.groupoid}
    {T U W : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hW : B.Contains W.left}

open Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme.Hom (comp)
open StackMHS.Descent.Groupoid

variable {K L : GroupoidScheme S}
    {a : GroupoidScheme.Hom K D.derealization}
    {b : GroupoidScheme.Hom K E.derealization}

/-- A comparison of the ordinary maps to the stack X along a pair
of groupoid morphisms, natural on scheme-valued points. -/
structure Square (P : GroupoidPresentation B S hS X) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS X) (E : SchemePresentation Q.groupoid)
    (a : GroupoidScheme.Hom K D.derealization) (b : GroupoidScheme.Hom K E.derealization) where
  app : ∀ {T : Over S} (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects},
    u = x ≫ a.mapObjects → v = x ≫ b.mapObjects → (pt P D hT u ≅ pt Q E hT v)
  isOver : ∀ {T : Over S} (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b.mapObjects),
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (app hT x hu hv).hom
  restriction : ∀ {T U : Over S} (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (x : T ⟶ K.objects) (y : U ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    {u' : U ⟶ D.derealization.objects} {v' : U ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b.mapObjects)
    (hu' : u' = y ≫ a.mapObjects) (hv' : v' = y ≫ b.mapObjects)
    (_ : x = g ≫ y) (h : u = g ≫ u') (k : v = g ≫ v'),
    (app hT x hu hv).hom ≫ res Q E hT hU g k =
      res P D hT hU g h ≫ (app hU y hu' hv').hom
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
      vert P D hT m ms mt ≫ (app hT y hu' hv').hom

attribute [instance] Square.isOver

namespace Link

attribute [local implicit_reducible] hom

variable (a : GroupoidScheme.Hom K D.derealization)
    {hO : B.Contains K.objects.left} (hA : B.Contains K.arrows.left)
    {b : K.objects ⟶ E.derealization.objects}
    (e : Link P D Q E hO a.mapObjects b)

def atPoint (hT : B.Contains T.left) (x : T ⟶ K.objects)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ E.derealization.objects}
    (hu : u = x ≫ a.mapObjects) (hv : v = x ≫ b) :
    pt P D hT u ≅ pt Q E hT v :=
  eqToIso (congrArg (pt P D hT) hu) ≪≫ asIso (e.component hT x) ≪≫
    eqToIso (congrArg (pt Q E hT) hv.symm)

/-- A link commutes with the maps from the common groupoid to the stack. -/
def square : Square P D Q E a (e.hom a hA) where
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

end Link

namespace Square

variable (e : Square P D Q E a b)

/-- A square pulled back along a groupoid morphism. -/
def precomp (f : GroupoidScheme.Hom L K) :
    Square P D Q E (comp f a) (comp f b) where
  app hT x _ _ hu hv := e.app hT (x ≫ f.mapObjects)
    (hu.trans (Category.assoc _ _ _).symm) (hv.trans (Category.assoc _ _ _).symm)
  isOver := by
    intro T hT x u v hu hv
    exact e.isOver _ _ _ _
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    exact e.restriction hT hU g _ _ _ _ _ _ (by rw [h, Category.assoc]) k l
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    refine e.vertical hT _ _ (r ≫ f.mapArrows) _ _ _ _ ?_ ?_
      (hm.trans (Category.assoc _ _ _).symm) (hn.trans (Category.assoc _ _ _).symm)
      ms mt ns nt
    · rw [Category.assoc, f.map_source, ← Category.assoc, hs]
    · rw [Category.assoc, f.map_target, ← Category.assoc, ht]

def symm : Square Q E P D b a where
  app hT x _ _ hu hv := (e.app hT x hv hu).symm
  isOver := by
    intro T hT x u v hu hv
    exact IsHomLift.lift_id_inv X.p _ (e.app hT x hv hu)
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    apply (cancel_epi (e.app hT x hv hu).hom).mp
    rw [Iso.symm_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc,
      e.restriction hT hU g x y hv hu hv' hu' h l k, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    apply (cancel_epi (e.app hT x hv hu).hom).mp
    rw [Iso.symm_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc,
      e.vertical hT x y r hv hu hv' hu' hs ht hn hm ns nt ms mt, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

def trans {R : GroupoidPresentation B S hS X} {F : SchemePresentation R.groupoid}
    {c : GroupoidScheme.Hom K F.derealization} (d : Square Q E R F b c) :
    Square P D R F a c where
  app hT x _ _ hu hv := e.app hT x hu rfl ≪≫ d.app hT x rfl hv
  isOver := by
    intro T hT x u v hu hv
    simp only [Iso.trans_hom]
    infer_instance
  restriction := by
    intro T U hT hU g x y u v u' v' hu hv hu' hv' h k l
    have m : x ≫ b.mapObjects = g ≫ y ≫ b.mapObjects := by rw [h, Category.assoc]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc,
      d.restriction hT hU g x y rfl hv rfl hv' h m l, ← Category.assoc,
      e.restriction hT hU g x y hu rfl hu' rfl h k m, Category.assoc]
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' hs ht m n hm hn ms mt ns nt
    have rs : (r ≫ b.mapArrows) ≫ E.derealization.source = x ≫ b.mapObjects := by
      rw [Category.assoc, b.map_source, ← Category.assoc, hs]
    have rt : (r ≫ b.mapArrows) ≫ E.derealization.target = y ≫ b.mapObjects := by
      rw [Category.assoc, b.map_target, ← Category.assoc, ht]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc,
      d.vertical hT x y r rfl hv rfl hv' hs ht rfl hn rs rt ns nt, ← Category.assoc,
      e.vertical hT x y r hu rfl hu' rfl hs ht hm rfl ms mt rs rt, Category.assoc]

section Same

variable {a' : GroupoidScheme.Hom K D.derealization}
    (d : Square P D P D a a') (hO : B.Contains K.objects.left) (hA : B.Contains K.arrows.left)

/-- Evaluate on the universal object of K. -/
def atId : pt P D hO a.mapObjects ⟶ pt P D hO a'.mapObjects :=
  (d.app hO (𝟙 _) (Category.id_comp _).symm (Category.id_comp _).symm).hom

instance atId_lift :
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hO)) (d.atId hO) :=
  d.isOver _ _ _ _

theorem arrow_atId (hT : B.Contains T.left) (x : T ⟶ K.objects) :
    arrow P D (d.app hT x rfl rfl).hom = x ≫ arrow P D (d.atId hO) := by
  have h := d.restriction hT hO x x (𝟙 _) rfl rfl
    (Category.id_comp a.mapObjects).symm (Category.id_comp a'.mapObjects).symm
    (Category.comp_id _).symm rfl rfl
  have hh := congrArg (arrow P D) h
  rw [arrow_comp_res, arrow_res_comp] at hh
  exact hh

/-- Recover an internal natural isomorphism from the square over X
by evaluating on universal objects and arrows. -/
def twoIso : TwoIso a a' where
  arrow := arrow P D (d.atId hO)
  source := arrow_source P D _
  target := target_of_lift P D _
  naturality := by
    have he := d.vertical hA K.source K.target (𝟙 _) rfl rfl rfl rfl
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp a.mapArrows).symm
      (Category.id_comp a'.mapArrows).symm a.map_source a.map_target a'.map_source a'.map_target
    have hh := congrArg (arrow P D) he
    rw [arrow_vert_comp P D _ _ (by rw [arrow_source, target_of_lift]),
      arrow_vert_comp P D _ _ (by rw [arrow_source, target_of_lift])] at hh
    refine (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ ?_).trans
      (hh.symm.trans (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ ?_))
    · exact (d.arrow_atId hO hA K.target).symm
    · exact (vert_arrow _ _ _ _ _ _).symm
    · exact vert_arrow _ _ _ _ _ _
    · exact d.arrow_atId hO hA K.source

end Same

end Square

end StackMHS.Descent.AtlasPoints
