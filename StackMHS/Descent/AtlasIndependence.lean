module

public import StackMHS.Descent.AtlasSquare
public import StackMHS.Geometry.AtlasLink

/-!
# Independence and the cocycle for changes of atlas

The localized isomorphism of two SFT presentations of the same stack
is characterized by a universal comparison property. On any further
SFT groupoid, two morphisms to the presentations compatible in the
stack become equal upon composing with this isomorphism. The proof
pulls the test groupoid back along the first leg of a common chart.
The second morphisms then agree up to an internal natural isomorphism.

The property implies independence of the chart, the two projections,
and the isomorphism in the fibre. It also gives the three-chart cocycle.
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

open Stacks.Groupoids AlgebraicGeometry.GroupoidScheme
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

namespace Link

theorem middle_contains (h : B.Contains W.left) :
    B.Contains (restrict D.derealization p).groupoid.objects.left ∧
    B.Contains (restrict D.derealization p).groupoid.arrows.left :=
  ⟨containsObjects _ h, containsArrows _ h⟩

variable (e : Link P D Q E hW p q)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom] [IsSFT W.hom]

local notation "π" => Presentation.project S
local notation "A" => Presentation.of D.derealization
local notation "C" => Presentation.of E.derealization
local notation "M" => Presentation.of (Restriction.groupoid (restrict D.derealization p))

abbrev firstLeg (p : W ⟶ D.derealization.objects) :
    Presentation.of (restrict D.derealization p).groupoid ⟶ A :=
  (restrict D.derealization p).hom

abbrev secondLeg : M ⟶ C := e.second

def spanSquare : Square P D Q E (Presentation.hom (firstLeg p))
    (Presentation.hom e.secondLeg) :=
  let R := restrict D.derealization p
  (e.atRestriction R).square R.hom (containsArrows R hW)

variable [Smooth p.left] [Surjective p.left]

/-- Pull a test groupoid back along the first leg so that the map to
the first presentation lifts through the middle of the span. -/
theorem lift_first (hW : B.Contains W.left)
    {K : Presentation S} (hO : B.Contains K.groupoid.objects.left)
    (hA : B.Contains K.groupoid.arrows.left) (a : K ⟶ A) :
    ∃ (L : Presentation S) (i : L ⟶ K) (j : L ⟶ M),
      B.Contains L.groupoid.objects.left ∧ B.Contains L.groupoid.arrows.left ∧
      IsIso ((π).map i) ∧ i ≫ a = j ≫ firstLeg p := by
  let r := restrict D.derealization p
  let f : K.groupoid.objects ⟶ D.derealization.objects := (Presentation.hom a).mapObjects
  let g := r.hom.mapObjects
  let u := pullback.fst f g
  let v := pullback.snd f g
  have hp := IsPullback.of_hasPullback f g
  have : IsSFT (pullback f g).hom := isSFT_pullback hp
  have hC : B.Contains (pullback f g).left :=
    B.contains_pullback_left _ _ hO (containsObjects r hW)
  have : Smooth u.left := MorphismProperty.of_isPullback (P := @Smooth)
    (hp.flip.map (Over.forget S)) (restriction_smooth r)
  have : Surjective u.left := MorphismProperty.of_isPullback (P := @Surjective)
    (hp.flip.map (Over.forget S)) (restriction_surjective r)
  let t := restrict K.groupoid u
  let L := Presentation.of t.groupoid
  let i : L ⟶ K := t.hom
  have hi : IsIso ((π).map i) := Presentation.isIso_project i
    ⟨⟨restrictionFullyFaithful t⟩, Or.inl ⟨restriction_smooth t, restriction_surjective t⟩⟩
  have ho : (eqToHom t.objects_eq ≫ v) ≫ r.hom.mapObjects =
      (Presentation.hom (i ≫ a)).mapObjects := by
    change (_ ≫ v) ≫ g = t.hom.mapObjects ≫ f
    rw [Category.assoc, ← show u ≫ f = v ≫ g from pullback.condition, t.mapObjects_eq, Category.assoc]
  obtain ⟨j, ⟨hj, he⟩, _⟩ := lift_hom r.hom (restrictionFullyFaithful r)
    (Presentation.hom (i ≫ a)) _ ho
  refine ⟨L, i, j, ?_, ?_, hi, ?_⟩
  · change B.Contains t.groupoid.objects.left
    rw [t.objects_eq]
    exact hC
  · change B.Contains t.groupoid.arrows.left
    rw [t.arrows_eq]
    exact B.contains_pullback_left _ _
      (B.contains_pullback_left u K.groupoid.target hC hA)
      (B.contains_pullback_left K.groupoid.source u hA hC)
  · change Presentation.hom (i ≫ a) = AlgebraicGeometry.GroupoidScheme.Hom.comp j r.hom
    exact CartesianOver.groupoidHom_ext _ _
      (ho.symm.trans (congrArg (· ≫ r.hom.mapObjects) hj.symm)) he.symm

variable [Smooth q.left] [Surjective q.left]

omit [Smooth p.left] [Surjective p.left] in
theorem secondLeg_isIso : IsIso ((π).map e.secondLeg) :=
  inferInstanceAs (IsIso e.secondIso.hom)

theorem modelIso_span : (π).map e.secondLeg ≫ e.modelIso.hom = (π).map (firstLeg p) :=
  e.secondIso.hom_inv_id_assoc (firstIso (p := p)).hom

/-- Universal characterization of the comparison on arbitrary test
groupoids. The maps a and b need not be refinements. -/
theorem modelIso_spec {K : Presentation S} (hO : B.Contains K.groupoid.objects.left)
    (hA : B.Contains K.groupoid.arrows.left) (a : K ⟶ A) (b : K ⟶ C)
    (d : Square P D Q E (Presentation.hom a) (Presentation.hom b)) :
    (π).map b ≫ e.modelIso.hom = (π).map a := by
  obtain ⟨L, i, j, hL, hR, hi, hj⟩ := lift_first (p := p) hW hO hA a
  have sq : Square P D Q E (Presentation.hom (i ≫ a)) (Presentation.hom (i ≫ b)) :=
    d.precomp (Presentation.hom i)
  rw [hj] at sq
  have sq' : Square P D Q E (Presentation.hom (j ≫ firstLeg p))
      (Presentation.hom (j ≫ e.secondLeg)) := e.spanSquare.precomp (Presentation.hom j)
  have h : (π).map (i ≫ b) = (π).map (j ≫ e.secondLeg) :=
    Presentation.project_eq_of_twoIso ((sq.symm.trans sq').twoIso hL hR)
  apply (cancel_epi ((π).map i)).mp
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    modelIso_span, ← Functor.map_comp, ← Functor.map_comp, hj]

/-- Independence of the common chart and its comparison 2-isomorphism. -/
theorem modelIso_eq {W' : Over S} {hW' : B.Contains W'.left}
    {p' : W' ⟶ D.derealization.objects} {q' : W' ⟶ E.derealization.objects}
    [IsSFT W'.hom] [Smooth p'.left] [Surjective p'.left]
    [Smooth q'.left] [Surjective q'.left] (e' : Link P D Q E hW' p' q') :
    e.modelIso = e'.modelIso := by
  have := e.secondLeg_isIso
  apply Iso.ext
  apply (cancel_epi ((π).map e.secondLeg)).mp
  obtain ⟨hO, hA⟩ := middle_contains (p := p) hW
  exact e.modelIso_span.trans
    (e'.modelIso_spec (K := M) hO hA (firstLeg p) e.secondLeg e.spanSquare).symm

variable {R : GroupoidPresentation B S hS X} {F : SchemePresentation R.groupoid}
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom]
    {p' : U ⟶ E.derealization.objects} {q' : U ⟶ F.derealization.objects}
    [IsSFT U.hom] [Smooth p'.left] [Surjective p'.left] [Smooth q'.left] [Surjective q'.left]
    (e' : Link Q E R F hU p' q')

/-- Two composable comparisons obey the same universal rule as a
direct comparison. -/
theorem modelIso_trans_spec {K : Presentation S} (hO : B.Contains K.groupoid.objects.left)
    (hA : B.Contains K.groupoid.arrows.left) (a : K ⟶ A)
    (c : K ⟶ Presentation.of F.derealization)
    (d : Square P D R F (Presentation.hom a) (Presentation.hom c)) :
    (π).map c ≫ e'.modelIso.hom ≫ e.modelIso.hom = (π).map a := by
  obtain ⟨L, i, j, hL, hR, hi, hj⟩ := lift_first (p := p) hW hO hA a
  have sq : Square P D Q E (Presentation.hom (i ≫ a))
      (Presentation.hom (j ≫ e.secondLeg)) := by
    rw [hj]
    exact e.spanSquare.precomp (Presentation.hom j)
  have sq' : Square P D R F (Presentation.hom (i ≫ a)) (Presentation.hom (i ≫ c)) :=
    d.precomp (Presentation.hom i)
  have hc := e'.modelIso_spec hL hR (j ≫ e.secondLeg) (i ≫ c) (sq.symm.trans sq')
  apply (cancel_epi ((π).map i)).mp
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, hc,
    e.modelIso_spec hL hR (i ≫ a) (j ≫ e.secondLeg) sq, Functor.map_comp]

/-- Cocycle for any three changes of charts. -/
theorem modelIso_trans {u : T ⟶ D.derealization.objects} {v : T ⟶ F.derealization.objects}
    [IsSFT T.hom] [Smooth u.left] [Surjective u.left] [Smooth v.left] [Surjective v.left]
    (e'' : Link P D R F hT u v) : e'.modelIso ≪≫ e.modelIso = e''.modelIso := by
  have := e''.secondLeg_isIso
  apply Iso.ext
  apply (cancel_epi ((π).map e''.secondLeg)).mp
  obtain ⟨hO, hA⟩ := middle_contains (p := u) hT
  exact (e.modelIso_trans_spec e' (K := Presentation.of (restrict D.derealization u).groupoid)
    hO hA (firstLeg u) e''.secondLeg e''.spanSquare).trans e''.modelIso_span.symm

section Inverse

/-- The inverse comparison over the same chart. -/
def symm (e : Link P D Q E hW p q) : Link Q E P D hW q p where
  iso := e.iso.symm
  isOver := IsHomLift.lift_id_inv X.p _ e.iso

/-- Equality of chart points gives a comparison over any chart. -/
def self (P : GroupoidPresentation B S hS X) (D : SchemePresentation P.groupoid)
    (hW : B.Contains W.left) (p : W ⟶ D.derealization.objects) :
    Link P D P D hW p p where
  iso := Iso.refl _
  isOver := IsHomLift.id (pt_base P D _ _)

/-- Every change from a chart to itself is the identity. -/
theorem modelIso_self {r : W ⟶ D.derealization.objects}
    [Smooth r.left] [Surjective r.left] (d : Link P D P D hW p r) :
    d.modelIso = Iso.refl ((π).obj A) := by
  have h := congrArg CategoryTheory.Iso.hom (d.modelIso_trans d d)
  apply Iso.ext
  apply (cancel_epi d.modelIso.hom).mp
  rw [Iso.refl_hom, Category.comp_id]
  exact h

theorem modelIso_symm : e.symm.modelIso = e.modelIso.symm := by
  have h := e.modelIso_trans e.symm (self P D hW p)
  rw [modelIso_self] at h
  apply Iso.ext
  apply (cancel_mono e.modelIso.hom).mp
  rw [Iso.symm_hom, Iso.inv_hom_id]
  exact congrArg CategoryTheory.Iso.hom h

end Inverse

end Link

end StackMHS.Descent.AtlasPoints
