/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Lefschetz/An.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Betti.Lefschetz.Space
public import StackMHS.Betti.An.Basic
public import StackMHS.Betti.Point.SFT

/-! # Complex points as spaces

For schemes over a base, we get spaces over the base's space of
complex points, and in particular a functor to topological spaces
(`SFT.anFunctor`) at each complex base point.
-/
@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Space over the base's space of complex points. -/
def anOver (S : Scheme.{0}) : SFT S ⥤ SpaceOver (S.pt ℂ) where
  obj A := ⟨A.X.pt ℂ, ⟨_, A.π.continuous_pt⟩⟩
  map f := ⟨⟨_, f.hom.continuous_pt⟩, f.pt_over⟩
  map_id _ := SpaceOver.Hom.ext (ContinuousMap.ext Scheme.pt.pt_id)
  map_comp f g := SpaceOver.Hom.ext (ContinuousMap.ext (Scheme.pt.pt_comp f.hom g.hom))

/-- Space of complex points over a point. -/
abbrev anFunctor (s : S.pt ℂ) : SFT S ⥤ TopCat :=
  anOver S ⋙ SpaceOver.fiber s

lemma anFunctor_obj (s : S.pt ℂ) (A : SFT S) :
    (anFunctor s).obj A = TopCat.of (A.pt s) := rfl

lemma anFunctor_map_apply (s : S.pt ℂ) {A B : SFT S} (f : A ⟶ B) (x : A.pt s) :
    (anFunctor s).map f x = f.pt x := rfl

end AlgebraicGeometry.SFT
