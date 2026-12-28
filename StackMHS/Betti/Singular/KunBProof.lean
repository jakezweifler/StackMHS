/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/KunBProof.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Keep assembly hypotheses explicit and disable the concrete instance lint.
-/
module

public import StackMHS.Betti.Singular.KunB
public import StackMHS.Betti.Singular.AnRegular
import StackMHS.Betti.Singular.Kunneth
import StackMHS.Betti.Cell.Kunneth
import StackMHS.Betti.An.SFT

set_option linter.concreteInstances false

/-!
# Betti Künneth on cells

Apply MV induction vertexwise.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.Betti

variable {I : Type*} [Category* I] [CartesianMonoidalCategory I]
  (F : I ⥤ TopCat.{0}) (k : Type) [Field k]
  (prod : ∀ x y : I, IsHomeomorph
    ((F.map (fst x y)).hom.prodMk (F.map (snd x y)).hom))
include prod

lemma kunneth_cross (x y : I) (h : MVFinite (F.obj x) ∨ MVFinite (F.obj y)) :
    ((cross F k).app x y).Kunneth k := by
  erw [cross_via_extCup, Cx.Pairing.post_kunneth_iff extCupMul_bilinear (pull_linear k _)
    (pull_qiso_of_homeo _ (prod x y))]
  exact h.elim (fun hx => hx.kunneth k) (fun hy => kunneth_swap.mpr (hy.kunneth k))

lemma kunneth_cross_cell (X Y : Cell I)
    (h : (∀ a, MVFinite (F.obj (X.X a))) ∨ (∀ b, MVFinite (F.obj (Y.X b)))) :
    ((cross F k).cell X Y).Kunneth k :=
  Cx.Cross.kunneth_cell (cross_bilinear F)
    (fun a b => kunneth_cross F k prod _ _ (h.imp (· a) (· b)))

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

theorem KunB.assemblyStep [Betti.AnRegular] : KunB where
  kunneth s R _ X Y :=
    Betti.kunneth_cross_cell (SFT.anFunctor s) R
      (fun x y => (SFT.prodPtHomeo x y s).isHomeomorph)
      X Y (.inl fun a => (X.X a).mvFinite s)

end OAI.NumberTheory.Transcendence.Cell
