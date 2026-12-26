module

public import StackMHS.Descent.AtlasFibration
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion

/-!
# Restriction morphisms and fibre morphisms between chart points

An arrow named by the identity in a chart restricts the object along
its base map. Whiskering an arrow with such a restriction amounts to
pulling back the generalized arrow or leaving it unchanged, according
to which side is restricted.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : BasedCategory.{v,w} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X) (D : SchemePresentation P.groupoid)

/-- The equivalence from the quotient makes X fibred in groupoids. -/
theorem fibered (P : GroupoidPresentation B S hS X) : X.p.IsFiberedInGroupoids :=
  StacksRepresentableCFG.isFiberedInGroupoids_of_equivalenceOver P.equivalence.symm
    (isFiberedInGroupoids_quotientStack P.groupoid)

variable {T U V : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hV : B.Contains V.left} {x : T ⟶ D.derealization.objects}
    {y : U ⟶ D.derealization.objects} {z : V ⟶ D.derealization.objects}

/-- A restriction along g, allowing a chosen representative of its source. -/
def res (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (h : x = g ≫ y) : pt P D hT x ⟶ pt P D hU y :=
  mkHom P D hT hU g (x ≫ D.derealization.identity)
    (by rw [Category.assoc, D.derealization.source_identity, Category.comp_id])
    (by rw [Category.assoc, D.derealization.target_identity, Category.comp_id, h])

theorem res_base (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (h : x = g ≫ y) :
    base P D (res P D hT hU g h) = g := mkHom_base _ _ _ _ _ _ _ _

theorem res_arrow (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (h : x = g ≫ y) :
    arrow P D (res P D hT hU g h) = x ≫ D.derealization.identity :=
  mkHom_arrow _ _ _ _ _ _ _ _

instance res_lift (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (h : x = g ≫ y) :
    X.p.IsHomLift (schemeSiteMap B hS hT hU g) (res P D hT hU g h) :=
  (lift_iff P D _ _).mpr (res_base P D hT hU g h)

instance res_cartesian (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (h : x = g ≫ y) :
    X.p.IsStronglyCartesian (schemeSiteMap B hS hT hU g) (res P D hT hU g h) :=
  (fibered P).isStronglyCartesian_homLift _ _

theorem arrow_res_comp (hT : B.Contains T.left)
    (g : T ⟶ U) (h : x = g ≫ y) (m : pt P D hU y ⟶ pt P D hV z) :
    arrow P D (res P D hT hU g h ≫ m) = g ≫ arrow P D m := by
  have r := D.derealization.right_identity T (g ≫ arrow P D m) (by
    simp only [Category.assoc, D.derealization.target_identity, Category.comp_id])
  refine (arrow_comp P D _ _ (by rw [Category.assoc, arrow_source, arrow_target])).trans ?_
  refine (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ ?_).trans r
  · rw [res_base]
  · rw [res_arrow, h, ← Category.assoc _ D.derealization.source,
      Category.assoc g (arrow P D m), arrow_source]

theorem arrow_comp_res (hV : B.Contains V.left)
    (g : U ⟶ V) (h : y = g ≫ z) (m : pt P D hT x ⟶ pt P D hU y) :
    arrow P D (m ≫ res P D hU hV g h) = arrow P D m := by
  have l := D.derealization.left_identity T (arrow P D m) (by
    rw [Category.assoc, Category.assoc, D.derealization.source_identity, Category.comp_id])
  refine (arrow_comp P D _ _ (by rw [Category.assoc, arrow_source, arrow_target])).trans ?_
  refine (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ rfl).trans l
  rw [res_arrow, ← Category.assoc, ← arrow_target, Category.assoc]

theorem res_comp (hT : B.Contains T.left) (hU : B.Contains U.left) (hV : B.Contains V.left)
    (f : T ⟶ U) (g : U ⟶ V) (h : x = f ≫ y) (k : y = g ≫ z)
    (q : T ⟶ V) (e : q = f ≫ g) :
    res P D hT hU f h ≫ res P D hU hV g k =
      res P D hT hV q (show x = q ≫ z by rw [h, k, e, Category.assoc]) := by
  apply ext P D
  · rw [base_comp, res_base, res_base, res_base, e]
  · rw [arrow_comp_res, res_arrow, res_arrow]

variable {x' x'' : T ⟶ D.derealization.objects}

/-- The vertical arrow in the total stack specified by a chart arrow. -/
def vert (hT : B.Contains T.left) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x) (ht : r ≫ D.derealization.target = x') :
    pt P D hT x ⟶ pt P D hT x' :=
  mkHom P D hT hT (𝟙 T) r hs (ht.trans (Category.id_comp _).symm)

theorem vert_base (hT : B.Contains T.left) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x) (ht : r ≫ D.derealization.target = x') :
    base P D (vert P D hT r hs ht) = 𝟙 T := mkHom_base _ _ _ _ _ _ _ _

theorem vert_arrow (hT : B.Contains T.left) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x) (ht : r ≫ D.derealization.target = x') :
    arrow P D (vert P D hT r hs ht) = r := mkHom_arrow _ _ _ _ _ _ _ _

instance vert_lift (hT : B.Contains T.left) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x) (ht : r ≫ D.derealization.target = x') :
    X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) (vert P D hT r hs ht) :=
  (lift_id_iff P D _).mpr (vert_base _ _ _ _ _ _)

theorem target_of_lift (m : pt P D hT x ⟶ pt P D hT x')
    [X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) m] :
    arrow P D m ≫ D.derealization.target = x' := by
  rw [arrow_target, (lift_id_iff P D m).mp inferInstance, Category.id_comp]

theorem arrow_vert_comp (m : pt P D hT x ⟶ pt P D hT x')
    (n : pt P D hT x' ⟶ pt P D hT x'')
    [X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) m]
    (h : arrow P D n ≫ D.derealization.source = arrow P D m ≫ D.derealization.target) :
    arrow P D (m ≫ n) = D.derealization.compose (arrow P D n) (arrow P D m) h := by
  refine (arrow_comp P D m n (by rw [Category.assoc, arrow_source, arrow_target])).trans
    (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ rfl)
  rw [(lift_id_iff P D m).mp inferInstance, Category.id_comp]

theorem vertical_injective (m n : pt P D hT x ⟶ pt P D hT x')
    [X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) m]
    [X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) n]
    (h : arrow P D m = arrow P D n) : m = n :=
  ext P D (((lift_id_iff P D m).mp inferInstance).trans
    ((lift_id_iff P D n).mp inferInstance).symm) h

theorem vert_unique (m : pt P D hT x ⟶ pt P D hT x')
    [X.p.IsHomLift (𝟙 (schemeSiteObject B hS hT)) m]
    (r : T ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = x)
    (ht : r ≫ D.derealization.target = x') (he : arrow P D m = r) :
    vert P D hT r hs ht = m :=
  vertical_injective P D _ _ ((vert_arrow _ _ _ _ _ _).trans he.symm)

/-- Fibre arrows restrict along a change of the test scheme. -/
theorem vert_res {y' : U ⟶ D.derealization.objects}
    (hT : B.Contains T.left) (hU : B.Contains U.left) (g : T ⟶ U)
    (hx : x = g ≫ y) (hx' : x' = g ≫ y')
    (r : U ⟶ D.derealization.arrows) (hs : r ≫ D.derealization.source = y)
    (ht : r ≫ D.derealization.target = y')
    (r' : T ⟶ D.derealization.arrows) (hs' : r' ≫ D.derealization.source = x)
    (ht' : r' ≫ D.derealization.target = x') (he : r' = g ≫ r) :
    vert P D hT r' hs' ht' ≫ res P D hT hU g hx' =
      res P D hT hU g hx ≫ vert P D hU r hs ht := by
  apply ext P D
  · rw [base_comp, base_comp, res_base, res_base, vert_base, vert_base,
      Category.id_comp, Category.comp_id]
  · rw [arrow_comp_res, arrow_res_comp, vert_arrow, vert_arrow, he]

end StackMHS.Descent.AtlasPoints
