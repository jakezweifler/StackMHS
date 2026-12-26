module

public import StackMHS.Hodge.PresentationPair
public import StackMHS.Hodge.SimplicialPairExact

/-!
# The long exact sequence for localized pairs of presentations

The relative sequence of the simplicial nerve is compatible with all
strict squares. The universal property for natural transformations
then gives compatibility with every morphism in the localization of
presentation pairs, including zigzags.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite StackMHS.Betti StackMHS.GroupoidBetti

namespace StackMHS.Presentation.Pair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {j : ℤ}
  {A B : Pair (Sp K)}

/-- The map from relative to ordinary cohomology of the ambient groupoid. -/
def projection (A : Pair (Sp K)) : cohomology s i A ⟶ GroupoidBetti.cohomology s i A.right.groupoid :=
  (SimplicialPair.projection s i).app (op ((nerves _).obj A))

/-- The boundary map on the cohomology of the source groupoid. -/
def connecting (A : Pair (Sp K)) (e : i + 1 = j) :
    GroupoidBetti.cohomology s i A.left.groupoid ⟶ cohomology s j A :=
  (SimplicialPair.connecting s i e).app (op ((nerves _).obj A))

theorem longExact (A : Pair (Sp K)) :
    MHSCat.LongExact (fun i => projection s i A)
      (fun i => pull s i (Presentation.hom A.hom))
      (fun {_ _} e => connecting s _ A e) :=
  SimplicialPair.longExact s ((nerves _).obj A)

@[reassoc] theorem projection_naturality (f : A ⟶ B) :
    (relative s i).map f.op ≫ projection s i A =
      projection s i B ≫ pull s i (Presentation.hom f.right) :=
  (SimplicialPair.projection s i).naturality ((nerves _).map f).op

@[reassoc] theorem connecting_naturality (f : A ⟶ B) (e : i + 1 = j) :
    pull s i (Presentation.hom f.left) ≫ connecting s i A e =
      connecting s i B e ≫ (relative s j).map f.op :=
  (SimplicialPair.connecting s i e).naturality ((nerves _).map f).op

@[reassoc] theorem restriction_naturality (f : A ⟶ B) :
    pull s i (Presentation.hom f.right) ≫ pull s i (Presentation.hom A.hom) =
      pull s i (Presentation.hom B.hom) ≫ pull s i (Presentation.hom f.left) :=
  (SimplicialPair.restriction s i).naturality ((nerves _).map f).op

section Lift

variable {C D : Type*} [Category* C] [Category* D] {W : MorphismProperty C}

/-- Extend a naturality relation from actual arrows to localized arrows. -/
private theorem natural_localized (F G : W.Localizationᵒᵖ ⥤ D)
    (t : ∀ X, F.obj (op (W.Q.obj X)) ⟶ G.obj (op (W.Q.obj X)))
    (h : ∀ {X Y} (f : X ⟶ Y), F.map (W.Q.map f).op ≫ t X = t Y ≫ G.map (W.Q.map f).op)
    {X Y} (f : W.Q.obj X ⟶ W.Q.obj Y) :
    F.map f.op ≫ t X = t Y ≫ G.map f.op := by
  let p : W.Q ⋙ G.rightOp ⟶ W.Q ⋙ F.rightOp :=
    { app := fun X => (t X).op
      naturality := fun _ _ u => Quiver.Hom.unop_inj (h u).symm }
  let q := Localization.Construction.natTransExtension p
  have hq (Z) : q.app (W.Q.obj Z) = (t Z).op :=
    congr_app (Localization.Construction.whiskerLeft_natTransExtension p) Z
  have e := q.naturality f
  rw [hq, hq] at e
  exact (congrArg Quiver.Hom.unop e).symm

end Lift

variable {S : Scheme.{0}}

/-- Components of a map of localized pairs in the original localization. -/
abbrev left (f : (project _).obj A ⟶ (project _).obj B) :
    (Presentation.project _).obj A.left ⟶ (Presentation.project _).obj B.left :=
  ((toArrows _).map f).left

abbrev right (f : (project _).obj A ⟶ (project _).obj B) :
    (Presentation.project _).obj A.right ⟶ (Presentation.project _).obj B.right :=
  ((toArrows _).map f).right

theorem toArrows_map {A B : Pair S} (f : A ⟶ B) :
    (toArrows _).map ((project _).map f) = (Presentation.project _).mapArrow.map f :=
  eq_of_heq (Functor.hcongr_hom toArrows_fac f)

@[simp] theorem left_project (f : A ⟶ B) :
    left ((project _).map f) = (Presentation.project _).map f.left :=
  congrArg Arrow.Hom.left (toArrows_map f)

@[simp] theorem right_project (f : A ⟶ B) :
    right ((project _).map f) = (Presentation.project _).map f.right :=
  congrArg Arrow.Hom.right (toArrows_map f)

abbrev ambient := ((toArrows (Sp K)) ⋙ Arrow.rightFunc).op ⋙ Presentation.localized s i
abbrev boundary := ((toArrows (Sp K)) ⋙ Arrow.leftFunc).op ⋙ Presentation.localized s i

variable (f : (project _).obj A ⟶ (project _).obj B)

@[reassoc] theorem projection_localized :
    pullback s i f ≫ projection s i A =
      projection s i B ≫ Presentation.pullback s i (right f) := by
  refine natural_localized (W := changes (Sp K)) (localized s i) (ambient s i)
    (projection s i) ?_ f
  intro X Y u
  change pullback s i ((project _).map u) ≫ projection s i X =
    projection s i Y ≫ Presentation.pullback s i (right ((project _).map u))
  rw [pullback_project, right_project, Presentation.pullback_project]
  exact projection_naturality s i u

@[reassoc] theorem connecting_localized (e : i + 1 = j) :
    Presentation.pullback s i (left f) ≫ connecting s i A e =
      connecting s i B e ≫ pullback s j f := by
  refine natural_localized (W := changes (Sp K)) (boundary s i) (localized s j)
    (fun X => connecting s i X e) ?_ f
  intro X Y u
  change Presentation.pullback s i (left ((project _).map u)) ≫ connecting s i X e =
    connecting s i Y e ≫ pullback s j ((project _).map u)
  rw [left_project, Presentation.pullback_project, pullback_project]
  exact connecting_naturality s i u e

@[reassoc] theorem restriction_localized :
    Presentation.pullback s i (right f) ≫ pull s i (Presentation.hom A.hom) =
      pull s i (Presentation.hom B.hom) ≫ Presentation.pullback s i (left f) := by
  refine natural_localized (W := changes (Sp K)) (ambient s i) (boundary s i)
    (fun X => pull s i (Presentation.hom X.hom)) ?_ f
  intro X Y u
  change Presentation.pullback s i (right ((project _).map u)) ≫
      pull s i (Presentation.hom X.hom) =
    pull s i (Presentation.hom Y.hom) ≫ Presentation.pullback s i (left ((project _).map u))
  rw [left_project, right_project, Presentation.pullback_project, Presentation.pullback_project]
  exact restriction_naturality s i u

end StackMHS.Presentation.Pair
