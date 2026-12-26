module

import StackMHS.Hodge.DMStack

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack StackMHS

#check @FiniteTypeAtlas.chart_lft
#check @FiniteTypeAtlas.exists_sft
#check @FiniteTypeAtlas.nonempty_model
#check @DMStack.ofStack
#check @DMStack.ordinary
#check @DMStack.pull_comp
#check @DMStack.inModelIso
#check @DMStack.weight_bounds

#print axioms FiniteTypeAtlas.smooth
#print axioms FiniteTypeAtlas.chart_lft
#print axioms FiniteTypeAtlas.compact
#print axioms FiniteTypeAtlas.exists_sft
#print axioms FiniteTypeAtlas.nonempty_model
#print axioms FiniteTypeAtlas.ofAffineDiagonal
#print axioms FiniteTypeAtlas.ofDM
#print axioms DMStack.ofStack
#print axioms DMStack.isoOfMaps
#print axioms DMStack.ofMap_eq_iff
#print axioms DMStack.ordinary
#print axioms DMStack.pull_id
#print axioms DMStack.pull_comp
#print axioms DMStack.pull_eq_of_iso
#print axioms DMStack.inModelIso
#print axioms DMStack.weight_bounds

universe w

variable {B : BigFppfSite.{0}} {h : B.Contains (Sp ℂ)}

/-- No chart, diagonal or cohomological descent instance is supplied. -/
example (X : AlgebraicStacks.{0,w} B (Sp ℂ) h)
    (ht : AlgebraicStacks.IsFiniteType B (Sp ℂ) h (structureMorphism B (Sp ℂ) h X))
    (hd : IsDeligneMumfordStack.{0,w} B (Sp ℂ) h X.val.val)
    (hs : IsSeparatedOver B (Sp ℂ) h X) :
    let U := DMStack.ofStack X ht hd hs
    (DMStack.H (RingHom.id ℂ) 2 U).str.W 4 = ⊤ :=
  (DMStack.weight_bounds (RingHom.id ℂ) 2 (DMStack.ofStack X ht hd hs)).2

/-- Two maps that are inverse up to 2-isomorphism give an isomorphism of MHS. -/
example {X Y : DMStack.{w} B (Sp ℂ) h} (f : X.obj.stack ⟶ Y.obj.stack)
    (g : Y.obj.stack ⟶ X.obj.stack) (a : f ≫ g ≅ 𝟙 X.obj.stack)
    (b : g ≫ f ≅ 𝟙 Y.obj.stack) (i : ℤ) :
    IsIso (DMStack.pull (U := X) (V := Y) (RingHom.id ℂ) i f) :=
  (DMStack.ordinary (RingHom.id ℂ) i).map_isIso
    (DMStack.isoOfMaps (X := X) (Y := Y) f g a b).op.hom
