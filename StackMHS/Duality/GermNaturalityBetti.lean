module

public import StackMHS.Duality.GermNaturality
public import StackMHS.Duality.GermCone

/-!
# Naturality of the comparison with Betti cohomology

The comparison is a map from invariant cohomology even in the absence
of positive row exactness. Naturality requires no assumptions on the
simplicial maps or on the pairs.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality

section Abstract

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) {A B A' B' : Cell C}

def germIso (A : Cell C) (i : ℤ) : A.HS F ℚ i ≃ₗ[ℚ] (A.coh (diagram F)).H i :=
  LinearEquiv.ofBijective ((A.cohTrans (toGerms F)).H i).toRatLinearMap (total_qiso F A i)

theorem germIso_natural (f : A ⟶ B) (i : ℤ) (x : B.HS F ℚ i) :
    germIso F A i (Cell.pullS F ℚ i f x) =
      (Cell.pull (diagram F) f).H i (germIso F B i x) :=
  (Cx.square_H_apply (Cell.cohNat_naturality (.ofNatTrans (toGerms F)) f) x).symm

theorem coneEquiv_natural (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (w : a ≫ g = f ≫ b) (i : ℤ) (x : (Cx.fiber (Cell.pull (diagram F) g)).H i) :
    Cell.pullS F ℚ i (Cell.coneMap _ _ _ _ w) (coneEquiv F g i x) =
      coneEquiv F f i ((Cx.fiber.map _ _ (Cell.pull_square (diagram F) _ _ _ _ w)).H i x) := by
  apply (coneEquiv F f i).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (Cell.cohConeIso (diagram F) f).hom.H i
    (germIso F _ i (Cell.pullS F ℚ i _ (coneEquiv F g i x))) = _
  rw [germIso_natural, Cx.square_H_apply (Cell.cohConeIso_naturality _ _ _ _ _ w)]
  exact congrArg _ ((coneEquiv F g i).symm_apply_apply x)

end Abstract

variable {S : Scheme.{0}} (s : S.pt ℂ)

def toOrdinary (X : SimplicialObject (SFT S)) (i : ℤ) :
    (invariant s X).H i →ₗ[ℚ] SimplicialBetti.HB s ℚ X i :=
  (germIso _ (obj (stableLevel 0 i) X) i).symm.toLinearMap.comp
    ((fromInvariant (diagram (SFT.anFunctor s)) (augment X) (stableLevel 0 i)).H i).toRatLinearMap

theorem toOrdinary_natural {X Y : SimplicialObject (SFT S)} (f : X ⟶ Y) (i : ℤ)
    (x : (invariant s Y).H i) :
    SimplicialBetti.pullB s ℚ i f (toOrdinary s Y i x) =
      toOrdinary s X i ((invPull s f).H i x) := by
  let n := stableLevel 0 i
  apply (germIso (SFT.anFunctor s) (obj n X) i).injective
  rw [toOrdinary, toOrdinary, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  unfold SimplicialBetti.pullB SimplicialBetti.pullS
  rw [germIso_natural, LinearEquiv.apply_symm_apply]
  exact Cx.square_H_apply (pull_fromInvariant (diagram (SFT.anFunctor s)) (augment X) (augment Y) f n) x

variable {K : Type} [Field K] (t : K →+* ℂ)

def toPair (P : SimplicialPair.Pair K) (i : ℤ) :
    (Relative.invariant (Sp.pt t) P).H i →ₗ[ℚ] (SimplicialPair.cohomology t i).obj (op P) :=
  (pairEquiv t P i).toLinearMap.comp
    ((Relative.comparison (Sp.pt t) P (stableLevel 0 i)).H i).toRatLinearMap

theorem toPair_natural {P Q : SimplicialPair.Pair K} (u : P ⟶ Q) (i : ℤ)
    (x : (Relative.invariant (Sp.pt t) Q).H i) :
    MHSCat.hom ((SimplicialPair.cohomology t i).map u.op) (toPair t Q i x) =
      toPair t P i ((relPull (Sp.pt t) u).H i x) := by
  let n := stableLevel 0 i
  have h := coneEquiv_natural (SFT.anFunctor (Sp.pt t)) _ _ _ _ (square u n) i
    ((Relative.comparison (Sp.pt t) Q n).H i x)
  rw [Cx.square_H_apply (comparison_natural (Sp.pt t) u n)] at h
  exact h

end StackMHS.Betti.GermSum.Naturality
