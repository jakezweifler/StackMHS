import StackMHS.Hodge.DMWeightZero

open StackMHS AlgebraicGeometry AlgebraicGeometry.Stack

#check @DMStack.weightZero_vanishes
#check @DMStack.complex_weightZero_vanishes
#print axioms DMStack.weightZero_vanishes
#print axioms DMStack.complex_weightZero_vanishes

universe w

example {B : BigFppfSite.{0}} {h : B.Contains (Sp ℂ)}
    (Y : AlgebraicStacks.{0,w} B (Sp ℂ) h)
    (hft : AlgebraicStacks.IsFiniteType B (Sp ℂ) h (structureMorphism B (Sp ℂ) h Y))
    (hdm : IsDeligneMumfordStack.{0,w} B (Sp ℂ) h Y.val.val)
    (hsep : IsSeparatedOver B (Sp ℂ) h Y)
    (hsm : AlgebraicStacks.IsSmooth B (Sp ℂ) h (structureMorphism B (Sp ℂ) h Y))
    (q : ℤ) (hq : 0 < q) :
    (DMStack.H (RingHom.id ℂ) q (DMStack.ofStack Y hft hdm hsep)).str.W 0 = ⊥ :=
  DMStack.complex_weightZero_vanishes _ hsm _ hq
