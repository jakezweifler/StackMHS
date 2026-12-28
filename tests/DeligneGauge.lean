module

import StackMHS.Duality.DeligneGauge

open AlgebraicGeometry CategoryTheory MonoidalCategory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Cell
open StackMHS.Betti

#check @deligneGauge
#check @deligneGauge_actB
#print axioms tripleBilinear_crossB
#print axioms deligneAction
#print axioms deligneComplexAction
#print axioms deligneGauge
#print axioms deligneGauge_actB

variable {K : Type} [Field K] (s : K →+* ℂ) (X : Cell (SchFT K)) (i : ℤ)
    (p q : ℤ) (x : X.HB (Sp.pt s) ℂ i)
    (hx : x ∈ delignePiece (X.W s ℂ i) (X.F s i) (X.barF s i) (p,q))

include hx

/-- The first coordinate detects Hodge level. -/
example : (deligneGauge s (AddMonoidHom.fst ℤ ℤ)).actB X i x = (2 : ℂ) ^ p • x :=
  deligneGauge_actB s _ X i (p,q) x hx

/-- The sum of the coordinates detects weight. -/
example : (deligneGauge s (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)).actB X i x =
    (2 : ℂ) ^ (p + q) • x :=
  deligneGauge_actB s _ X i (p,q) x hx

omit hx in
/-- The cross product commutes with the gauge for an arbitrary integral character. -/
example (a : (ℤ × ℤ) →+ ℤ) (Y : Cell (SchFT K)) (j : ℤ) (y : Y.HB (Sp.pt s) ℂ j) :
    (deligneGauge s a).actB (X ⊗ Y) (i+j) (crossB (Sp.pt s) ℂ rfl x y) =
      crossB (Sp.pt s) ℂ rfl ((deligneGauge s a).actB X i x) ((deligneGauge s a).actB Y j y) :=
  (deligneGauge s a).actB_cross rfl x y
