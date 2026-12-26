/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/Excision.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Hodge.Cx.Cart
public import StackMHS.Betti.Singular.Basic
public import StackMHS.Betti.An.Arrow
public import StackMHS.Geometry.Deep.ProjectiveLine.Induction

/-!
# Betti excision on schemes

Interface: proper excision (abstract blow-up, in particular closed Mayer–Vietoris)
and Nisnevich excision for singular cochains, any coefficients.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Betti

class BettiExcision : Prop where
  excision {S : Scheme.{0}} (s : S.pt ℂ) (A : Type) [AddCommGroup A] {Z X Y W : SFT S}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y) :
    IsExcision i.hom f.hom →
    IsPullback g.hom j.hom i.hom f.hom →
    Cx.IsCart (pull A (i.an s)) (pull A (f.an s)) (pull A (g.an s)) (pull A (j.an s))
  proper {S : Scheme.{0}} (s : S.pt ℂ) (A : Type) [AddCommGroup A] {Z X Y W : SFT S}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y) [IsClosedImmersion j.hom] :
    IsProperExcision i.hom f.hom →
    g ≫ i = j ≫ f →
    f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom →
    Cx.IsCart (pull A (i.an s)) (pull A (f.an s)) (pull A (g.an s)) (pull A (j.an s))

end OAI.NumberTheory.Transcendence
