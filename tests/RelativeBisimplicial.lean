module

import StackMHS.Weights.RelativeBisimplicialAtlas

/-! Relative spectral sequence through finite ranges for actual NC atlases. -/

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Betti StackMHS.Boundary
open StackMHS.Weights StackMHS.Weights.RelativeBisimplicial

#check @firstPageIso
#check @firstPage_d
#check @cechAbutment
#check @NCAtlas.relativeFirstPageIso
#check @NCAtlas.relativeFirstPage_d
#check @NCAtlas.relativeAbutment
#check @NCAtlas.ordinaryHomologyIso
#check @NCAtlas.distinctHomologyIso

#print axioms shiftedExact
#print axioms shifted_delta
#print axioms coneMap_exact
#print axioms coneMap_delta
#print axioms initial_delta
#print axioms outer_augment
#print axioms augment_zero
#print axioms inc_comp
#print axioms layer_exact
#print axioms qiso_piece
#print axioms connecting_piece
#print axioms delta_first
#print axioms delta_positive
#print axioms RelativeBisimplicial.delta
#print axioms RelativeBisimplicial.connecting
#print axioms supported
#print axioms shiftIso_inv_apply
#print axioms firstPageIso
#print axioms coneAbutment
#print axioms comparePair
#print axioms comparison_left
#print axioms coneComparison
#print axioms cechAbutment
#print axioms rowD_first
#print axioms rowD_succ
#print axioms levelIso_inv_connecting
#print axioms firstPage_d
#print axioms NCAtlas.relativeAbutment
#print axioms NCAtlas.coefficientIso_d
#print axioms NCAtlas.relativeFirstPageIso
#print axioms NCAtlas.relativeFirstPage_d
#print axioms NCAtlas.ordinaryHomologyIso
#print axioms NCAtlas.signedHomologyIso
#print axioms NCAtlas.distinctHomologyIso

noncomputable section

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
  [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
  (s : K →+* ℂ)

/-- A single finite rectangle suffices in a chosen relative degree. -/
example (n : ℕ) :
    Abutment (A.relativeSequence s (n + 1) (n + 1)) n
      ((SimplicialPair.cohomology s n).obj (op A.pair)) :=
  A.relativeAbutment s (Nat.lt_succ_self n) (Nat.lt_succ_self n)

/-- The augmentation is present at the left edge, including H⁰. -/
example (q : ℕ) :
    ((A.relativeSequence s (q + 1) 1).page 1).X (0, q) ≅
      (simplicialFunctor s q).obj (op A.ambient) :=
  A.relativeFirstPageIso s (q + 1) 0 q (by decide) (Nat.lt_succ_self q)

/-- The signed complex of distinct branches supplies the actual E₂ term. -/
example (p q : ℕ) :
    (A.distinctRow s q).cochains.homology p ≅
      ((A.relativeSequence s (q + 1) p).page 2).X (p, q) :=
  A.distinctHomologyIso s (q + 1) p q (Nat.lt_succ_self p) (Nat.lt_succ_self q) ≪≫
    (A.relativeSequence s (q + 1) p).iso 1 2 (p, q)
