module

public import StackMHS.Weights.ConvergenceCechMatching
public import StackMHS.Hodge.SchemeFunctor
public import StackMHS.Hodge.SchemeDescent

/-!
# Equalizer descent for the top two grades of singular cohomology

For a smooth or étale surjection U → X between separated finite-type
schemes, the diagram of w-graded Hⁿ on X, U and U ×ₓ U is an equalizer
for w ≥ 2n−1. This uses ordinary singular cohomology on complex points.
Neither X nor U is required to be smooth over the ground field.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialBetti

namespace StackMHS.Weights.CechPower

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (p : Arrow (SchFT K))
  (n : ℕ) (w : ℤ) (hw : 2 * (n : ℤ) - 1 ≤ w)
  (hd : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ n p.augmentedCechNerve))

/-- The pure MHS carried by the weight-w grade of ordinary Hⁿ. -/
abbrev singularGrade : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} :=
  schemeCohomology s n ⋙ grWeight w

/-- Equalizer for any map giving Čech descent in degree n. -/
def topIsLimit : IsLimit (pullbackFork p.hom (singularGrade s n w)) :=
  pullbackIsLimitOfIso p.hom (SimplicialTower.schemeGrade s n w)
    (Functor.isoWhiskerRight (singleNatIso s n) (grWeight w)) (schemeGradeIsLimit s p n w hw hd)

include hw hd in
/-- Injectivity and exactness on actual graded rational vector spaces. -/
theorem topLinear :
    Function.Injective ((schemePull s n p.hom).grWeightMap w) ∧
    Function.Exact ((schemePull s n p.hom).grWeightMap w)
      ((schemePull s n (pullback.snd p.hom p.hom)).grWeightMap w -
        (schemePull s n (pullback.fst p.hom p.hom)).grWeightMap w) :=
  matching_linear _ _ (topIsLimit s p n w hw hd)

include hw hd in
theorem topExistsUnique (x : Filtered.Graded (schemeMHS s n p.left).W w)
    (hx : (schemePull s n (pullback.fst p.hom p.hom)).grWeightMap w x =
      (schemePull s n (pullback.snd p.hom p.hom)).grWeightMap w x) :
    ∃! y : Filtered.Graded (schemeMHS s n p.right).W w,
      (schemePull s n p.hom).grWeightMap w y = x := by
  obtain ⟨hinj, hex⟩ := topLinear s p n w hw hd
  obtain ⟨y, hy⟩ := (hex x).mp (sub_eq_zero.mpr hx.symm)
  exact ⟨y, hy, fun z hz => hinj (hz.trans hy.symm)⟩

/-- Geometric local sections of the map on complex points suffice. -/
def localSectionsTopIsLimit
    (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom)) :
    IsLimit (pullbackFork p.hom (singularGrade s n w)) :=
  topIsLimit s p n w hw (SchemeDescent.bijective_of_cech (Sp.pt s) ℚ n _ p (Iso.refl _) hp)

variable [Surjective p.hom.hom]

/-- Descent for smooth surjections, on the original pullback projections. -/
def smoothTopIsLimit [Smooth p.hom.hom] :
    IsLimit (pullbackFork p.hom (singularGrade s n w)) :=
  localSectionsTopIsLimit s p n w hw (SchemeDescent.an_localSections_smooth (Sp.pt s) p.hom)

/-- The étale specialization. -/
def etaleTopIsLimit [Etale p.hom.hom] :
    IsLimit (pullbackFork p.hom (singularGrade s n w)) :=
  smoothTopIsLimit s p n w hw

include hw in
/-- Smooth Čech descent is already an exact sequence on these graded groups. -/
theorem smoothTopLinear [Smooth p.hom.hom] :
    Function.Injective ((schemePull s n p.hom).grWeightMap w) ∧
    Function.Exact ((schemePull s n p.hom).grWeightMap w)
      ((schemePull s n (pullback.snd p.hom p.hom)).grWeightMap w -
        (schemePull s n (pullback.fst p.hom p.hom)).grWeightMap w) :=
  topLinear s p n w hw (SchemeDescent.bijective_of_smooth (Sp.pt s) ℚ n _ p (Iso.refl _))

include hw in
theorem smoothTopExistsUnique [Smooth p.hom.hom]
    (x : Filtered.Graded (schemeMHS s n p.left).W w)
    (hx : (schemePull s n (pullback.fst p.hom p.hom)).grWeightMap w x =
      (schemePull s n (pullback.snd p.hom p.hom)).grWeightMap w x) :
    ∃! y : Filtered.Graded (schemeMHS s n p.right).W w,
      (schemePull s n p.hom).grWeightMap w y = x :=
  topExistsUnique s p n w hw (SchemeDescent.bijective_of_smooth (Sp.pt s) ℚ n _ p (Iso.refl _)) x hx

end StackMHS.Weights.CechPower
