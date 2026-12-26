module

public import StackMHS.Descent.StackMapSquare
public import StackMHS.Descent.AtlasIndependence

/-!
# Maps of localized presentations from local lifts of stack maps

A local lift with a smooth surjective left leg supplies a span
whose left leg becomes invertible upon localization. Characterize
the map on every representing square, including squares whose
legs are not invertible. Use this to prove independence of the
lift, compatibility with 2-isomorphisms, composition and the
identification of the identity with change of atlas.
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
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}

open Stacks.Groupoids AlgebraicGeometry.GroupoidScheme
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

namespace MapLink

open Link (firstLeg firstIso lift_first middle_contains containsObjects containsArrows)

variable {f : X ⥤ᵇ Y} (e : MapLink f P D Q E hW p q)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom] [IsSFT W.hom]

local notation "π" => Presentation.project S
local notation "A" => Presentation.of D.derealization
local notation "C" => Presentation.of E.derealization
local notation "M" => Presentation.of (Restriction.groupoid (restrict D.derealization p))

def atRestriction (R : Restriction D.derealization p) :
    MapLink f P D Q E (containsObjects R hW)
      R.hom.mapObjects (eqToHom R.objects_eq ≫ q) := by
  rw [R.mapObjects_eq]
  exact e.reindex _ _

/-- The right leg of the span obtained by restriction along p. -/
abbrev secondLeg : M ⟶ C :=
  let R := restrict D.derealization p
  (e.atRestriction R).hom R.hom (containsArrows R hW)

def spanSquare : MapSquare f P D Q E (Presentation.hom (firstLeg p))
    (Presentation.hom e.secondLeg) :=
  let R := restrict D.derealization p
  (e.atRestriction R).square R.hom (containsArrows R hW)

variable [Smooth p.left] [Surjective p.left]

theorem firstLeg_isIso : IsIso ((π).map (firstLeg p)) :=
  inferInstanceAs (IsIso (firstIso (p := p)).hom)

/-- The map of localized presentations carried by a local lift. -/
def modelMap : (π).obj A ⟶ (π).obj C :=
  (firstIso (p := p)).inv ≫ (π).map e.secondLeg

theorem modelMap_span : (π).map (firstLeg p) ≫ e.modelMap = (π).map e.secondLeg :=
  (firstIso (p := p)).hom_inv_id_assoc _

/-- Universal characterization using arbitrary representing squares. -/
theorem modelMap_spec {K : Presentation S} (hO : B.Contains K.groupoid.objects.left)
    (hA : B.Contains K.groupoid.arrows.left) (a : K ⟶ A) (b : K ⟶ C)
    (d : MapSquare f P D Q E (Presentation.hom a) (Presentation.hom b)) :
    (π).map a ≫ e.modelMap = (π).map b := by
  obtain ⟨L, i, j, hL, hR, hi, hj⟩ := lift_first (p := p) hW hO hA a
  have sq : MapSquare f P D Q E (Presentation.hom (i ≫ a)) (Presentation.hom (i ≫ b)) :=
    d.precomp (Presentation.hom i)
  rw [hj] at sq
  have sq' : MapSquare f P D Q E (Presentation.hom (j ≫ firstLeg p))
      (Presentation.hom (j ≫ e.secondLeg)) := e.spanSquare.precomp (Presentation.hom j)
  have h : (π).map (i ≫ b) = (π).map (j ≫ e.secondLeg) :=
    Presentation.project_eq_of_twoIso ((sq.compare sq').twoIso hL hR)
  apply (cancel_epi ((π).map i)).mp
  rw [← Category.assoc, ← Functor.map_comp, hj, Functor.map_comp,
    Category.assoc, modelMap_span, ← Functor.map_comp, ← Functor.map_comp, h]

/-- Two locally represented 2-isomorphic stack maps give equal morphisms. -/
theorem modelMap_eq_of_iso {g : X ⥤ᵇ Y}
    {p' : U ⟶ D.derealization.objects} {q' : U ⟶ E.derealization.objects}
    [IsSFT U.hom] [Smooth p'.left] [Surjective p'.left] (d : MapLink g P D Q E hU p' q')
    (i : f.toFunctor ≅ g.toFunctor)
    (hi : ∀ x, Y.p.IsHomLift (𝟙 (X.p.obj x)) (i.hom.app x)) :
    e.modelMap = d.modelMap := by
  have := firstLeg_isIso (p := p')
  apply (cancel_epi ((π).map (firstLeg p'))).mp
  obtain ⟨hO, hA⟩ := middle_contains (p := p') hU
  exact (e.modelMap_spec (K := Presentation.of (restrict D.derealization p').groupoid)
    hO hA (firstLeg p') d.secondLeg (d.spanSquare.ofIso i hi)).trans d.modelMap_span.symm

/-- No dependence on the local representative of a map. -/
theorem modelMap_eq {p' : U ⟶ D.derealization.objects} {q' : U ⟶ E.derealization.objects}
    [IsSFT U.hom] [Smooth p'.left] [Surjective p'.left] (d : MapLink f P D Q E hU p' q') :
    e.modelMap = d.modelMap :=
  e.modelMap_eq_of_iso d (Iso.refl _) fun x => IsHomLift.id (f.w_obj x)

/-- Composition only requires lifting the first span's right leg
along the second span's left leg. -/
theorem modelMap_comp {g : Y ⥤ᵇ Z}
    {R : GroupoidPresentation B S hS Z} {F : SchemePresentation R.groupoid}
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom]
    {p' : U ⟶ E.derealization.objects} {q' : U ⟶ F.derealization.objects}
    [IsSFT U.hom] [Smooth p'.left] [Surjective p'.left] (d : MapLink g Q E R F hU p' q')
    {u : T ⟶ D.derealization.objects} {v : T ⟶ F.derealization.objects}
    [IsSFT T.hom] [Smooth u.left] [Surjective u.left]
    (c : MapLink (BasedFunctor.comp f g) P D R F hT u v) :
    e.modelMap ≫ d.modelMap = c.modelMap := by
  obtain ⟨hO, hA⟩ := middle_contains (p := p) hW
  obtain ⟨L, i, j, hL, hR, hi, hj⟩ :=
    lift_first (p := p') (K := M) hU hO hA e.secondLeg
  have sq : MapSquare f P D Q E (Presentation.hom (i ≫ firstLeg p))
      (Presentation.hom (i ≫ e.secondLeg)) := e.spanSquare.precomp (Presentation.hom i)
  rw [hj] at sq
  have sq' : MapSquare g Q E R F (Presentation.hom (j ≫ firstLeg p'))
      (Presentation.hom (j ≫ d.secondLeg)) := d.spanSquare.precomp (Presentation.hom j)
  have := firstLeg_isIso (p := p)
  apply (cancel_epi ((π).map (firstLeg p))).mp
  apply (cancel_epi ((π).map i)).mp
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← Functor.map_comp, e.modelMap_spec hL hR (i ≫ firstLeg p) (j ≫ firstLeg p') sq,
    d.modelMap_spec hL hR (j ≫ firstLeg p') (j ≫ d.secondLeg) sq',
    c.modelMap_spec hL hR (i ≫ firstLeg p) (j ≫ d.secondLeg) (sq.trans sq')]

/-- When the stack map is an identity, the induced map is the inverse
of the chart comparison (whose direction was chosen for cohomology). -/
theorem modelMap_eq_inv {R : GroupoidPresentation B S hS X} {F : SchemePresentation R.groupoid}
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom] {r : W ⟶ F.derealization.objects}
    (d : MapLink (BasedFunctor.id X) P D R F hW p r)
    {u : T ⟶ D.derealization.objects} {v : T ⟶ F.derealization.objects}
    [IsSFT T.hom] [Smooth u.left] [Surjective u.left] [Smooth v.left] [Surjective v.left]
    (c : Link P D R F hT u v) : d.modelMap = c.modelIso.inv := by
  have := firstLeg_isIso (p := u)
  apply (cancel_epi ((π).map (firstLeg u))).mp
  obtain ⟨hO, hA⟩ := middle_contains (p := u) hT
  rw [d.modelMap_spec (K := Presentation.of (restrict D.derealization u).groupoid)
    hO hA (firstLeg u) c.secondLeg (MapSquare.ofSquare c.spanSquare),
    ← c.modelIso_span, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end MapLink

end StackMHS.Descent.AtlasPoints
