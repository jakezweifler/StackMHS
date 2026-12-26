import StackMHS.Betti.FiniteTransferNerve

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.FiniteTransfer

example {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsFinite (source G).hom] [Etale (source G).hom]
    (s : S.pt ℂ) (p : ℕ) (q : ℤ) (x : column s (StackMHS.Descent.Groupoid.nerve G) (p+1) q)
    (hx : differential s (StackMHS.Descent.Groupoid.nerve G) (p+1) q x = 0) :
    ∃ y, differential s (StackMHS.Descent.Groupoid.nerve G) p q y = x :=
  row_exact s (cartesian_nerve G) p q x hx

#print axioms face_square
#print axioms first_face_property
#print axioms cartesian_nerve
