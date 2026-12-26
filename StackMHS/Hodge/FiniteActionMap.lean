module

public import StackMHS.Geometry.ActionGroupoidMap
public import StackMHS.Hodge.FiniteAction

/-!
# Naturality of the Stacks finite action comparison

Groupoid pullback along an equivariant map agrees with the map on
invariant singular cohomology. This remains true after changing both
presentations compatibly in the localization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.GroupoidBetti

namespace StackMHS.FiniteAction

variable {K G H : Type} [Field K] [Group G] [Finite G] [Group H] [Finite H]
    (s : K →+* ℂ) (i : ℤ) {X Y : SchFT K} (a : G →* End X) (b : H →* End Y)
    (φ : G →* H) (f : X ⟶ Y) (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

@[reassoc] theorem cohomologyIso_naturality :
    pull s i (hom a b φ f e) ≫ (cohomologyIso s i a).hom =
      (cohomologyIso s i b).hom ≫
        MHSCat.ofHom (simplicialPull s i (ActionNerve.map a b φ f e)) :=
  FiniteDescent.pull_square (simplicialFunctor s i) (nerveIso_natural a b φ f e).symm

@[reassoc] theorem invariantsIso_naturality :
    pull s i (hom a b φ f e) ≫ (invariantsIso s i a).hom =
      (invariantsIso s i b).hom ≫ MHSCat.ofHom (ActionNerve.invariantPull s i a b φ f e) := by
  have h : MHSCat.ofHom (simplicialPull s i (ActionNerve.map a b φ f e)) ≫
        (ActionNerve.quotientIso s i a).hom =
      (ActionNerve.quotientIso s i b).hom ≫ MHSCat.ofHom (ActionNerve.invariantPull s i a b φ f e) :=
    ActionNerve.quotientIso_naturality s i a b φ f e
  unfold invariantsIso
  simp only [Iso.trans_hom]
  rw [← Category.assoc, cohomologyIso_naturality, Category.assoc, h, Category.assoc]

theorem invariantsIso_pull (y : cohomology s i (groupoid b)) :
    (MHSCat.hom (invariantsIso s i a).hom (MHSCat.hom (pull s i (hom a b φ f e)) y)).val =
      singularPull s i f (MHSCat.hom (invariantsIso s i b).hom y).val :=
  congrArg Subtype.val (congrArg (fun k => MHSCat.hom k y)
    (invariantsIso_naturality s i a b φ f e))

private theorem paste {A B C D E F : MHSCat.{0}}
    {x : A ⟶ D} {y : B ⟶ E} {z : C ⟶ F}
    {u : A ⟶ B} {v : B ⟶ C} {p : D ⟶ E} {q : E ⟶ F}
    (h : x ≫ p = u ≫ y) (k : y ≫ q = v ≫ z) :
    x ≫ p ≫ q = (u ≫ v) ≫ z := by
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

variable {P Q : Presentation (Sp K)}
    (u : (Presentation.project _).obj (presentation a) ≅ (Presentation.project _).obj P)
    (v : (Presentation.project _).obj (presentation b) ≅ (Presentation.project _).obj Q)
    (w : (Presentation.project _).obj P ⟶ (Presentation.project _).obj Q)

theorem viaPresentation_naturality
    (h : u.hom ≫ w = (Presentation.project _).map (presentationMap a b φ f e) ≫ v.hom) :
    Presentation.pullback s i w ≫ (viaPresentation s i a u).hom =
      (viaPresentation s i b v).hom ≫ MHSCat.ofHom (ActionNerve.invariantPull s i a b φ f e) := by
  have t : Presentation.pullback s i w ≫ (Presentation.compare s i u).hom =
      (Presentation.compare s i v).hom ≫ pull s i (hom a b φ f e) := by
    have hw := congrArg (Presentation.pullback s i) h
    rw [Presentation.pullback_comp, Presentation.pullback_comp,
      Presentation.pullback_project] at hw
    exact hw
  exact paste t (invariantsIso_naturality s i a b φ f e)

end StackMHS.FiniteAction
