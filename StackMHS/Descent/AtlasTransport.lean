module

public import StackMHS.Descent.AtlasRestriction

/-!
# Transport between stack presentations over a common chart

Given maps from W to two atlases, and an isomorphism in the fibre of
the stack over W between the two induced objects, restrict this
isomorphism to every test scheme mapping to W. Conjugating fibre
arrows by these isomorphisms yields a natural bijection on the arrows
of the two groupoids with endpoints in W.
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
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}

/-- A 2-isomorphism of the two maps from W to the stack, specified
by its value on W. -/
structure Link (P : GroupoidPresentation B S hS X) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS X) (E : SchemePresentation Q.groupoid)
    (hW : B.Contains W.left)
    (p : W ⟶ D.derealization.objects) (q : W ⟶ E.derealization.objects) where
  iso : pt P D hW p ≅ pt Q E hW q
  isOver : X.p.IsHomLift (𝟙 (schemeSiteObject B hS hW)) iso.hom

attribute [instance] Link.isOver

namespace Link

variable (e : Link P D Q E hW p q)

def component (hT : B.Contains T.left) (x : T ⟶ W) :
    pt P D hT (x ≫ p) ⟶ pt Q E hT (x ≫ q) :=
  Functor.IsCartesian.map X.p (schemeSiteMap B hS hT hW x)
    (res Q E hT hW x rfl) (res P D hT hW x rfl ≫ e.iso.hom)

instance component_lift (hT : B.Contains T.left) (x : T ⟶ W) :
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (e.component hT x) := by
  unfold component
  infer_instance

theorem component_fac (hT : B.Contains T.left) (x : T ⟶ W) :
    e.component hT x ≫ res Q E hT hW x rfl =
      res P D hT hW x rfl ≫ e.iso.hom := Functor.IsCartesian.fac _ _ _ _

instance component_iso (hT : B.Contains T.left) (x : T ⟶ W) :
    IsIso (e.component hT x) :=
  have := (fibered P).isStronglyCartesian_homLift (𝟙 (schemeSiteObject B hS hT))
    (e.component hT x)
  Functor.IsStronglyCartesian.isIso_of_base_isIso
    (p := X.p) (f := 𝟙 (schemeSiteObject B hS hT)) _

instance component_inv_lift (hT : B.Contains T.left) (x : T ⟶ W) :
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (inv (e.component hT x)) :=
  IsHomLift.lift_id_inv_isIso X.p _ _

theorem component_natural (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (x : T ⟶ W) (y : U ⟶ W) (h : x = g ≫ y) :
    e.component hT x ≫ res Q E hT hU g
      (show x ≫ q = g ≫ y ≫ q by rw [h, Category.assoc]) =
    res P D hT hU g (show x ≫ p = g ≫ y ≫ p by rw [h, Category.assoc]) ≫ e.component hU y := by
  apply Functor.IsStronglyCartesian.ext X.p (schemeSiteMap B hS hU hW y)
    (res Q E hU hW y (show y ≫ q = y ≫ q from rfl)) (schemeSiteMap B hS hT hU g)
  rw [Category.assoc, res_comp Q E _ _ _ _ _ _ _ x h, component_fac,
    Category.assoc, component_fac, ← Category.assoc, res_comp P D _ _ _ _ _ _ _ x h]

/-- The vertical arrow of the second atlas obtained by transport. -/
def move (hT : B.Contains T.left) (x y : T ⟶ W) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) :
    pt Q E hT (x ≫ q) ⟶ pt Q E hT (y ≫ q) :=
  inv (e.component hT x) ≫ vert P D hT r hs ht ≫ e.component hT y

instance move_lift (hT : B.Contains T.left) (x y : T ⟶ W) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) :
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (e.move hT x y r hs ht) := by
  unfold move
  infer_instance

/-- The arrow of the second groupoid determined by the corresponding
vertical arrow. -/
def image (hT : B.Contains T.left) (x y : T ⟶ W) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) : T ⟶ E.derealization.arrows :=
  arrow Q E (e.move hT x y r hs ht)

theorem image_source (hT : B.Contains T.left) (x y : T ⟶ W)
    (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) :
    e.image hT x y r hs ht ≫ E.derealization.source = x ≫ q :=
  arrow_source Q E _

theorem image_target (hT : B.Contains T.left) (x y : T ⟶ W)
    (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) :
    e.image hT x y r hs ht ≫ E.derealization.target = y ≫ q :=
  target_of_lift Q E _

theorem move_fac (hT : B.Contains T.left) (x y : T ⟶ W)
    (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p) :
    e.component hT x ≫ e.move hT x y r hs ht = vert P D hT r hs ht ≫ e.component hT y := by
  rw [move, IsIso.hom_inv_id_assoc]

theorem image_natural (hT : B.Contains T.left) (hU : B.Contains U.left) (g : T ⟶ U)
    (x y : U ⟶ W) (r : U ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p)
    (x' y' : T ⟶ W) (r' : T ⟶ D.derealization.arrows)
    (hs' : r' ≫ D.derealization.source = x' ≫ p)
    (ht' : r' ≫ D.derealization.target = y' ≫ p)
    (hx : x' = g ≫ x) (hy : y' = g ≫ y) (hr : r' = g ≫ r) :
    e.image hT x' y' r' hs' ht' = g ≫ e.image hU x y r hs ht := by
  have hm : e.move hT x' y' r' hs' ht' ≫ res Q E hT hU g
        (show y' ≫ q = g ≫ y ≫ q by rw [hy, Category.assoc]) =
      res Q E hT hU g (show x' ≫ q = g ≫ x ≫ q by rw [hx, Category.assoc]) ≫
        e.move hU x y r hs ht := by
    apply (cancel_epi (e.component hT x')).mp
    rw [← Category.assoc, move_fac, Category.assoc, component_natural _ _ _ _ _ _ hy,
      ← Category.assoc, vert_res P D _ _ g (by rw [hx, Category.assoc]) _ r hs ht _ _ _ hr,
      Category.assoc, ← Category.assoc (e.component _ _), component_natural _ _ _ _ _ _ hx,
      Category.assoc (res P D _ _ _ _) (e.component _ _), move_fac]
  have ha := congrArg (arrow Q E) hm
  rwa [arrow_comp_res, arrow_res_comp] at ha

/-- Full faithfulness of transport between prescribed endpoints. -/
theorem image_injective (hT : B.Contains T.left) (x y : T ⟶ W)
    (r r' : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = y ≫ p)
    (hs' : r' ≫ D.derealization.source = x ≫ p)
    (ht' : r' ≫ D.derealization.target = y ≫ p)
    (h : e.image hT x y r hs ht = e.image hT x y r' hs' ht') : r = r' := by
  have he := vertical_injective Q E (e.move hT x y r hs ht)
    (e.move hT x y r' hs' ht') h
  have hm : vert P D hT r hs ht = vert P D hT r' hs' ht' := by
    apply (cancel_mono (e.component hT y)).mp
    rw [← move_fac, ← move_fac, he]
  rw [← vert_arrow P D hT r hs ht, hm, vert_arrow]

theorem image_surjective (hT : B.Contains T.left) (x y : T ⟶ W)
    (k : T ⟶ E.derealization.arrows) (ks : k ≫ E.derealization.source = x ≫ q)
    (kt : k ≫ E.derealization.target = y ≫ q) :
    ∃ (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
      (ht : r ≫ D.derealization.target = y ≫ p), e.image hT x y r hs ht = k := by
  let m := e.component hT x ≫ vert Q E hT k ks kt ≫ inv (e.component hT y)
  have : X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) m := by unfold m; infer_instance
  refine ⟨arrow P D m, arrow_source P D m, target_of_lift P D m, ?_⟩
  unfold image move
  rw [vert_unique P D m _ _ _ rfl]
  simp only [m, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, vert_arrow]

theorem image_comp (hT : B.Contains T.left) (x y z : T ⟶ W)
    (a b c : T ⟶ D.derealization.arrows)
    (asrc : a ≫ D.derealization.source = y ≫ p)
    (atgt : a ≫ D.derealization.target = z ≫ p)
    (bsrc : b ≫ D.derealization.source = x ≫ p)
    (btgt : b ≫ D.derealization.target = y ≫ p)
    (csrc : c ≫ D.derealization.source = x ≫ p)
    (ctgt : c ≫ D.derealization.target = z ≫ p)
    (hab : a ≫ D.derealization.source = b ≫ D.derealization.target)
    (hc : c = D.derealization.compose a b hab)
    (h' : e.image hT y z a asrc atgt ≫ E.derealization.source =
      e.image hT x y b bsrc btgt ≫ E.derealization.target) :
    e.image hT x z c csrc ctgt =
      E.derealization.compose (e.image hT y z a asrc atgt) (e.image hT x y b bsrc btgt) h' := by
  have hv : vert P D hT c csrc ctgt = vert P D hT b bsrc btgt ≫ vert P D hT a asrc atgt := by
    apply vert_unique P D
    refine (arrow_vert_comp P D _ _ (by rw [vert_arrow, vert_arrow, hab])).trans ?_
    exact (groupoidCompose_arrow_eq _ _ _ _ _ _ (vert_arrow _ _ _ _ _ _)
      (vert_arrow _ _ _ _ _ _)).trans hc.symm
  have hm : e.move hT x z c csrc ctgt =
      e.move hT x y b bsrc btgt ≫ e.move hT y z a asrc atgt := by
    unfold move
    rw [hv]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact (congrArg (arrow Q E) hm).trans (arrow_vert_comp Q E _ _ h')

theorem arrow_identity (hT : B.Contains T.left) (u : T ⟶ D.derealization.objects) :
    arrow P D (𝟙 (pt P D hT u)) = u ≫ D.derealization.identity := by
  have eq := arrow_res_comp P D hT (𝟙 T) (Category.id_comp u).symm (𝟙 (pt P D hT u))
  rw [Category.comp_id, res_arrow, Category.id_comp] at eq
  exact eq.symm

theorem image_id (hT : B.Contains T.left) (x : T ⟶ W)
    (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x ≫ p)
    (ht : r ≫ D.derealization.target = x ≫ p)
    (hr : r = (x ≫ p) ≫ D.derealization.identity) :
    e.image hT x x r hs ht = (x ≫ q) ≫ E.derealization.identity := by
  have : X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (𝟙 (pt P D hT (x ≫ p))) :=
    IsHomLift.id (pt_base P D hT _)
  have h := vert_unique P D (𝟙 (pt P D hT (x ≫ p))) r hs ht
    ((arrow_identity hT _).trans hr.symm)
  unfold image move
  rw [h, Category.id_comp, IsIso.inv_hom_id, arrow_identity]

end Link

end StackMHS.Descent.AtlasPoints
