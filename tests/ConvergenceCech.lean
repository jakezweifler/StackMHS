module

import StackMHS.Weights.ConvergenceCech
import StackMHS.Weights.ConvergenceClosedTop
import StackMHS.Weights.ConvergenceClosedOne

/-! Run with `lake env lean tests/ConvergenceCech.lean`. -/

set_option linter.concreteInstances false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS StackMHS.Weights
open CechPower
open scoped Simplicial StackMHS.Betti

noncomputable section

#check @nerveIso
#check @singularEquiv
#check @singularEquiv_naturality
#check @zeroEquiv
#check @exactAt_positive
#check @transfer_hom
#check @quasiIso_pull
#print axioms CechPower.nerveIso
#print axioms CechPower.schemeIso
#print axioms CechPower.singularEquiv
#print axioms CechPower.singularEquiv_naturality
#print axioms CechPower.zeroEquiv
#print axioms CechPower.exactAt_positive
#print axioms CechPower.transfer_refl
#print axioms CechPower.transfer_trans
#print axioms CechPower.transfer_hom
#print axioms CechPower.homologyMap_eq_of_right_eq
#print axioms CechPower.quasiIso_pull

section Components

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  (p q : Arrow (SchFT K)) [Surjective p.hom.hom] [Etale p.hom.hom]
  [Smooth p.left.π] [IsQuasiProjective p.left.π]

-- Étale cover. The source hypotheses imply the level hypotheses automatically.
example : Smooth ((p.cechNerve) _⦋3⦌).π := CechPower.smooth p.hom 3
example : IsQuasiProjective ((p.cechNerve) _⦋3⦌).π := CechPower.quasiProjective p.hom 3

example : (cochains s p).homology 2 ≃ₗ[ℚ] (Betti.singularMHS s 2 p.right).W 0 :=
  singularEquiv s p 2

example : (cochains s p).homology 0 ≃ₗ[ℚ] (ZerothHomotopy (p.right.pt (Sp.pt s)) → ℚ) :=
  zeroEquiv s p

-- For a smooth quasi-projective base the differential from one-fold to
-- two-fold intersections is exact at the middle of the first three terms.
example [Smooth p.right.π] [IsQuasiProjective p.right.π] :
    (cochains s p).ExactAt 1 := exactAt_positive s p 1 (by decide)

-- A change from a smooth cover to an étale one over an isomorphism of bases.
variable [Surjective q.hom.hom] [Smooth q.hom.hom] [Smooth q.left.π]
  [IsQuasiProjective q.left.π] (f : p ⟶ q)

example [IsIso f.right] : QuasiIso (pull s p q f) := quasiIso_pull s p q f

example (x : (cochains s q).homology 2) :
    singularEquiv s p 2 (HomologicalComplex.homologyMap (pull s p q f) 2 x) =
      (Betti.singularPull s 2 f.right).weightMap 0 (singularEquiv s q 2 x) :=
  singularEquiv_naturality s p q f 2 x

end Components

section High

variable {K : Type} [Field K] (s : K →+* ℂ) (p : Arrow (SchFT K))
  [Surjective p.hom.hom] [Etale p.hom.hom]

-- No smoothness or projectivity over K is assumed.
example : IsLimit (pullbackFork p.hom (singularGrade s 0 0)) :=
  etaleTopIsLimit s p 0 0 (by decide)

example : IsLimit (pullbackFork p.hom (singularGrade s 1 1)) :=
  smoothTopIsLimit s p 1 1 (by decide)

example (x : Filtered.Graded (Betti.schemeMHS s 2 p.left).W 3)
    (hx : (Betti.schemePull s 2 (pullback.fst p.hom p.hom)).grWeightMap 3 x =
      (Betti.schemePull s 2 (pullback.snd p.hom p.hom)).grWeightMap 3 x) :
    ∃! y : Filtered.Graded (Betti.schemeMHS s 2 p.right).W 3,
      (Betti.schemePull s 2 p.hom).grWeightMap 3 y = x :=
  smoothTopExistsUnique s p 2 3 (by decide) x hx

example {Z : SchFT K} (D : Boundary.ClosedFamily Z (Fin 3)) :
    Function.Injective ((Betti.schemePull s 2 D.arrow.hom).grWeightMap 4) :=
  (closedTopLinear s D 2 4 (by decide)).1

#check @SimplicialTower.augmentationIsLimit
#check @topIsLimit
#check @smoothTopLinear
#check @smoothTopExistsUnique
#check @etaleTopIsLimit
#check @closedTopLinear
#print axioms SimplicialTower.augmentationMap_edge
#print axioms SimplicialTower.augmentationIsLimit
#print axioms SimplicialTower.splitAugmentationIsLimit
#print axioms CechPower.pairIso
#print axioms CechPower.face_zero_pair
#print axioms CechPower.face_one_pair
#print axioms CechPower.pullbackIsLimit
#print axioms CechPower.matching_existsUnique
#print axioms CechPower.schemeGradeIsLimit
#print axioms CechPower.localSectionsTopIsLimit
#print axioms CechPower.smoothTopLinear
#print axioms CechPower.smoothTopExistsUnique
#print axioms CechPower.etaleTopIsLimit
#print axioms CechPower.closedTopIsLimit
#print axioms CechPower.closedTopLinear
#print axioms CechPower.closedTopExistsUnique

end High

section Low

open OAI.NumberTheory.Transcendence.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (p q : Arrow (SchFT K))

-- No condition on the singularities of the source, target or intersections.
example (hd : DescentAt s p 1) :
    (cochains s p).homology 1 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) 1) :=
  oneKernelEquiv s p hd

example (hd : DescentAt s p 3) :
    LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) 3) ≤ (Betti.schemeMHS s 3 p.right).W 4 :=
  ker_le_weight s p 3 hd

-- Only smoothness and quasi-projectivity of the pieces, no conditions on intersections.
example {Z : SchFT K} (D : Boundary.ClosedFamily Z (Fin 4))
    [∀ i, Smooth (D.piece i).π] [∀ i, IsQuasiProjective (D.piece i).π] :
    (cochains s D.arrow).homology 1 ≃ₗ[ℚ] (Betti.schemeMHS s 1 Z).W 0 :=
  closedOneWeightZeroEquiv s D

variable [Surjective p.hom.hom] [Etale p.hom.hom] [Smooth p.left.π]
  [IsQuasiProjective p.left.π]

example :
    (oneCochains s p).homology 1 ≅ (singularGrade s 2 1).obj (op p.right) :=
  smoothGrOneIso s p 1

example [Smooth p.right.π] [IsQuasiProjective p.right.π] :
    (oneCochains s p).ExactAt 2 :=
  oneCochains_exactAt s p 2 (by decide)

example [Smooth p.right.π] [IsQuasiProjective p.right.π] :
    IsLimit (pullbackFork p.hom (Betti.schemeCohomology s 1)) :=
  smoothOneIsLimit s p

example [Surjective q.hom.hom] [Smooth q.hom.hom] [Smooth q.left.π]
    [IsQuasiProjective q.left.π] (f : p ⟶ q) [IsIso f.right] :
    QuasiIso (onePull s p q f) :=
  onePull_quasiIso s p q f

#check @CechPower.oneKernelEquiv
#check @CechPower.oneKernelEquiv_naturality
#check @CechPower.one_exact
#check @CechPower.smoothOneLinear
#check @CechPower.closedOneWeightZeroEquiv
#check @CechPower.grOneIso
#check @CechPower.smoothGrOneIso_naturality
#print axioms Filtered.comap_eq_of_graded_injective
#print axioms MHS.Hom.ker_eq_weight_of_grWeight_injective
#print axioms MHSCat.exact_of_grWeight_above
#print axioms CechPower.comap_weight
#print axioms CechPower.ker_le_weight
#print axioms CechPower.injective_zero
#print axioms CechPower.ker_one
#print axioms CechPower.one_exact
#print axioms CechPower.oneIsLimit
#print axioms CechPower.grOneIso
#print axioms CechPower.grOneIso_naturality
#print axioms CechPower.oneCochains_exactAt
#print axioms CechPower.onePull_quasiIso
#print axioms Abutment.oneZeroι_naturality
#print axioms SimplicialTower.ker_vertexPull
#print axioms SimplicialTower.oneLift_naturality
#print axioms SimplicialTower.componentHomologyIso_naturality
#print axioms CechPower.oneRowMap_exact
#print axioms CechPower.oneKernelEquiv
#print axioms CechPower.oneKernelEquiv_naturality
#print axioms CechPower.smoothOneLinear
#print axioms CechPower.smoothOneIsLimit
#print axioms SFTSum.smooth
#print axioms CechPower.closedOneKernelEquiv
#print axioms CechPower.closedOneWeightZeroEquiv
#print axioms CechPower.closedOneWeightZeroEquiv_naturality
#print axioms CechPower.closed_one_exact
#print axioms CechPower.closedOneIsLimit

end Low
