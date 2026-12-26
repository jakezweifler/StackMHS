module

public import StackMHS.Geometry.ConstantNerve
public import StackMHS.Hodge.Presentation
public import StackMHS.Hodge.SchemeFunctor

/-!
# Compatibility with ordinary scheme cohomology

Restrict the MHS functor on localized presentations along the canonical
functor from separated finite-type schemes. It is naturally isomorphic
to the geometric MHS on ordinary singular cohomology. First use the
constant strings of identity arrows and then contract the constant
simplicial diagram. For any smooth cover or cover with a section, the
Stacks Čech groupoid computes the same groups.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti StackMHS.Descent.Groupoid

namespace StackMHS.Presentation

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

/-- Evaluate the localized functor on schemes. -/
def representable : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} :=
  (schemes (Sp K) ⋙ project (Sp K)).op ⋙ localized s i

theorem representable_map {X Y : SchFT K} (f : X ⟶ Y) :
    (representable s i).map f.op = GroupoidBetti.pull s i (hom (schemeMap f)) :=
  localized_map s i (schemeMap f)

def constantCohomology : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} :=
  (SimplicialObject.const _).op ⋙ simplicialFunctor s i

/-- The constant simplicial diagram contracts naturally to its base. -/
def constantComparison : schemeFunctor s i ≅ constantCohomology s i :=
  NatIso.ofComponents (fun X =>
    splitDescentIso s i _ (SimplicialObject.Augmented.ExtraDegeneracy.const X.unop))
    (fun f => (splitDescentIso_natural s i (SimplicialObject.Augmented.const.map f.unop)
      (SimplicialObject.Augmented.ExtraDegeneracy.const _)
      (SimplicialObject.Augmented.ExtraDegeneracy.const _)).symm)

/-- The identity Čech groupoid and constant diagram have the same cohomology. -/
def stringsIso (X : SchFT K) :
    (representable s i).obj (op X) ≅ (constantCohomology s i).obj (op X) :=
  (simplicialFunctor s i).mapIso (schemeNerveIso X).op

theorem stringsIso_natural {X Y : SchFT K} (f : X ⟶ Y) :
    (representable s i).map f.op ≫ (stringsIso s i X).hom =
      (stringsIso s i Y).hom ≫ (constantCohomology s i).map f.op := by
  rw [representable_map]
  let F := simplicialFunctor s i
  let a := nerveMap (hom (schemeMap f))
  let b := (SimplicialObject.const _).map f
  have e : a.op ≫ (schemeNerveIso X).hom.op = (schemeNerveIso Y).hom.op ≫ b.op :=
    congrArg Quiver.Hom.op (schemeNerveIso_natural f)
  exact ((F.map_comp _ _).symm.trans (congrArg F.map e)).trans (F.map_comp _ _)

/-- Natural identification with the original singular MHS of a scheme. -/
def representableIso : representable s i ≅ schemeCohomology s i :=
  NatIso.ofComponents (fun X => stringsIso s i X.unop)
    (fun f => stringsIso_natural s i f.unop) ≪≫
    (constantComparison s i).symm ≪≫ singleNatIso s i

/-- The direction from ordinary cohomology to the groupoid presentation. -/
def ordinaryIso (X : SchFT K) :
    MHSCat.of (schemeMHS s i X) ≅ GroupoidBetti.cohomology s i (scheme X).groupoid :=
  ((representableIso s i).app (op X)).symm

theorem ordinaryIso_natural {X Y : SchFT K} (f : X ⟶ Y) :
    (ordinaryIso s i Y).hom ≫ GroupoidBetti.pull s i (hom (schemeMap f)) =
      MHSCat.ofHom (schemePull s i f) ≫ (ordinaryIso s i X).hom := by
  have e := (representableIso s i).inv.naturality f.op
  rw [representable_map] at e
  exact e.symm

variable {U X : Over (Sp K)} [IsSFT U.hom] [IsSFT X.hom] (p : U ⟶ X)

/-- The canonical map to the nerve of the Stacks Čech groupoid. -/
def toCech : (schemeCohomology s i).obj (op (ofOver X)) ⟶ GroupoidBetti.cohomology s i (cech p).groupoid :=
  (ordinaryIso s i (ofOver X)).hom ≫ GroupoidBetti.pull s i (hom (cechProjection p))

theorem toCech_isIso (h : refinements _ (cechProjection p)) : IsIso (toCech s i p) := by
  have := isIso_project _ h
  have ht : IsIso (pullback s i ((project _).map (cechProjection p))) :=
    (inferInstance : IsIso ((localized s i).map ((project _).map (cechProjection p)).op))
  rw [pullback_project] at ht
  exact ((ordinaryIso s i (ofOver X)) ≪≫ asIso (GroupoidBetti.pull s i (hom (cechProjection p)))).isIso_hom

def smoothCechIso [Smooth p.left] [Surjective p.left] :
    (schemeCohomology s i).obj (op (ofOver X)) ≅ GroupoidBetti.cohomology s i (cech p).groupoid :=
  @asIso _ _ _ _ (toCech s i p) (toCech_isIso s i p (cechProjection_refinement p))

def splitCechIso (b : X ⟶ U) (h : b ≫ p = 𝟙 X) :
    (schemeCohomology s i).obj (op (ofOver X)) ≅ GroupoidBetti.cohomology s i (cech p).groupoid :=
  @asIso _ _ _ _ (toCech s i p) (toCech_isIso s i p (cechProjection_split p b h))

end StackMHS.Presentation
