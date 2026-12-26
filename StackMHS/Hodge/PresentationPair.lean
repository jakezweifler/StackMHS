module

public import StackMHS.Geometry.PresentationPair
public import StackMHS.Hodge.Presentation
public import StackMHS.Hodge.SimplicialPair

/-!
# Relative cohomology of localized presentation pairs

Take the stable cone in the category of simplicial schemes. The adjacent
absolute groups descend to the localization of presentations. Hence the
relative functor inverts compatible changes at both ends and descends to
the localization of the category of strict arrows.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti

namespace StackMHS.Presentation.Pair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {A B C : Pair (Sp K)}

/-- Relative cohomology on the nerve of a homomorphism of groupoids. -/
def relative : (Pair (Sp K))ᵒᵖ ⥤ MHSCat.{0} :=
  (nerves (Sp K)).op ⋙ SimplicialPair.cohomology s i

abbrev cohomology (A : Pair (Sp K)) : MHSCat.{0} := (relative s i).obj (op A)

theorem absolute_isIso {P Q : Presentation (Sp K)} (f : P ⟶ Q)
    (h : IsIso ((Presentation.project _).map f)) :
    IsIso ((simplicialFunctor s i).map ((nerveFunctor _).map f).op) := by
  have t : IsIso ((Presentation.localized s i).map ((Presentation.project _).map f).op) :=
    inferInstance
  rw [Presentation.localized_map] at t
  exact t

theorem relative_isIso (f : A ⟶ B) (h : changes _ f) :
    IsIso ((relative s i).map f.op) :=
  SimplicialPair.isIso s i ((nerves _).map f)
    (absolute_isIso s (i-1) f.right h.2) (absolute_isIso s (i-1) f.left h.1)
    (absolute_isIso s i f.right h.2) (absolute_isIso s i f.left h.1)

theorem inverts : (changes (Sp K)).IsInvertedBy (relative s i).rightOp := by
  intro A B f h
  have := relative_isIso s i f h
  exact (inferInstance : IsIso ((relative s i).map f.op).op)

/-- Relative MHS functor on the localization, in opposite variance. -/
def localizedOp : Localized (Sp K) ⥤ (MHSCat.{0})ᵒᵖ :=
  Localization.Construction.lift (relative s i).rightOp (inverts s i)

theorem localizedOp_fac :
    project (Sp K) ⋙ localizedOp s i = (relative s i).rightOp :=
  Localization.Construction.fac _ _

theorem localizedOp_unique (F : Localized (Sp K) ⥤ (MHSCat.{0})ᵒᵖ)
    (h : project (Sp K) ⋙ F = (relative s i).rightOp) : F = localizedOp s i :=
  Localization.Construction.uniq F _ (h.trans (localizedOp_fac s i).symm)

def localized : (Localized (Sp K))ᵒᵖ ⥤ MHSCat.{0} := (localizedOp s i).leftOp

@[simp] theorem localized_obj (A : Pair (Sp K)) :
    (localized s i).obj (op ((project _).obj A)) = cohomology s i A := rfl

def pullback (f : (project _).obj A ⟶ (project _).obj B) :
    cohomology s i B ⟶ cohomology s i A :=
  (localized s i).map (X := op ((project _).obj B)) (Y := op ((project _).obj A)) f.op

@[simp] theorem pullback_project (f : A ⟶ B) :
    pullback s i ((project _).map f) = (relative s i).map f.op := by
  have e : (localizedOp s i).map ((project _).map f) = (relative s i).rightOp.map f :=
    eq_of_heq (Functor.hcongr_hom (localizedOp_fac s i) f)
  exact congrArg Quiver.Hom.unop e

@[simp] theorem pullback_id (A : Pair (Sp K)) :
    pullback s i (𝟙 ((project _).obj A)) = 𝟙 _ :=
  (localized s i).map_id (op ((project _).obj A))

theorem pullback_comp (f : (project _).obj A ⟶ (project _).obj B)
    (g : (project _).obj B ⟶ (project _).obj C) :
    pullback s i (f ≫ g) = pullback s i g ≫ pullback s i f :=
  (localized s i).map_comp g.op f.op

def compare (e : (project _).obj A ≅ (project _).obj B) :
    cohomology s i B ≅ cohomology s i A :=
  (localized s i).mapIso (X := op ((project _).obj B)) (Y := op ((project _).obj A)) e.op

theorem compare_trans (e : (project _).obj A ≅ (project _).obj B)
    (d : (project _).obj B ≅ (project _).obj C) :
    compare s i (e ≪≫ d) = compare s i d ≪≫ compare s i e :=
  Iso.ext (pullback_comp s i e.hom d.hom)

/-- The comparison along a span commutes with both actual pullbacks to
the common refinement. -/
theorem compare_zigzag (u : C ⟶ A) (v : C ⟶ B) (hu : changes _ u) (hv : changes _ v) :
    (compare s i (zigzag u v hu hv)).hom ≫ (relative s i).map u.op =
      (relative s i).map v.op := by
  have e : (project _).map u ≫ (zigzag u v hu hv).hom = (project _).map v := by
    have := isIso_project u hu
    let x := asIso ((project _).map u)
    change x.hom ≫ x.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  have h := congrArg (pullback s i) e
  rw [pullback_comp, pullback_project, pullback_project] at h
  exact h

end StackMHS.Presentation.Pair
