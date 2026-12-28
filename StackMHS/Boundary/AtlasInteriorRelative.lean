module

public import StackMHS.Boundary.AtlasInteriorRelativeClosed
public import StackMHS.Boundary.PresentationWeightZero
public import StackMHS.Hodge.PresentationPairExact

/-!
# Relative cohomology and the actual quotients of a normal crossings atlas

Connect the localized relative group of the pair to ordinary cohomology
of the fppf quotients of the original, closed and open groupoids. The
relative term is attached to the given pair. Independence from a change
of compactification is a separate question.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.SFTStack
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (i : ℤ) (hS : B.Contains (Sp ℂ))

local notation "s" => RingHom.id ℂ

/-- From relative cohomology to ordinary cohomology of the ambient quotient. -/
def stackToAmbient : A.stackRelative i ⟶ H s i (A.ambientStack.{w} hS) :=
  Presentation.Pair.projection s i A.presentationPair ≫ (A.ambientCohomology.{w} s i hS).inv

/-- Ordinary pullback on fppf quotient stacks. -/
abbrev stackBoundaryPull :
    H s i (A.ambientStack.{w} hS) ⟶ H s i (A.divisorStack.{w} hS) :=
  (ordinary s i).map (A.divisorStackMap.{w} hS).op

/-- Connecting morphism from the ordinary cohomology of the divisor quotient. -/
def stackFromDivisor ⦃i j : ℤ⦄ (e : i + 1 = j) :
    H s i (A.divisorStack.{w} hS) ⟶ A.stackRelative j :=
  (A.divisorCohomology.{w} s i hS).hom ≫ Presentation.Pair.connecting s i A.presentationPair e

@[reassoc] theorem stackToAmbient_nerve :
    A.stackToAmbient.{w} i hS ≫ (A.ambientCohomology.{w} s i hS).hom =
      Presentation.Pair.projection s i A.presentationPair := by
  erw [stackToAmbient, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Long exact sequence of MHS for the fixed pair. The adjacent ordinary
terms and the restriction morphism are values of the stack functor. -/
theorem stackRelativeLongExact :
    MHSCat.LongExact (fun i => A.stackToAmbient.{w} i hS)
      (fun i => A.stackBoundaryPull.{w} i hS) (A.stackFromDivisor.{w} hS) :=
  MHSCat.LongExact.of_iso _ _ _ _ _ _
    (fun _ => Iso.refl _) (fun i => A.ambientCohomology.{w} s i hS)
    (fun i => A.divisorCohomology.{w} s i hS)
    (fun i => (A.stackToAmbient_nerve.{w} i hS).trans (Category.id_comp _).symm)
    (fun i => A.divisorCohomology_natural.{w} s i hS)
    (fun _ => Category.comp_id _)
    (Presentation.Pair.longExact s A.presentationPair)

/-- Pullback along the morphism of quotients induced by the open subgroupoid. -/
abbrev stackOpenPull :
    H s i (A.ambientStack.{w} hS) ⟶ H s i (A.interiorStack.{w} hS) :=
  (ordinary s i).map (A.interiorStackMap.{w} hS).op

/-- Forget supports for the given compactification, computed by projection
to the ambient followed by restriction to the complement. -/
def stackForget : A.stackRelative i ⟶ H s i (A.interiorStack.{w} hS) :=
  A.stackToAmbient.{w} i hS ≫ A.stackOpenPull.{w} i hS

private theorem forget_square {P Q R X Y : MHSCat.{0}}
    {u : P ⟶ Q} {v : Q ⟶ R} {a : Q ⟶ X} {b : R ⟶ Y} {f : P ⟶ X} {g : X ⟶ Y}
    (h : u ≫ a = f) (h' : v ≫ b = a ≫ g) : (u ≫ v) ≫ b = f ≫ g := by
  rw [Category.assoc, h', ← Category.assoc, h]

@[reassoc] theorem stackForget_nerve :
    A.stackForget.{w} i hS ≫ (A.interiorCohomology.{w} s i hS).hom =
      Presentation.Pair.projection s i A.presentationPair ≫
        (simplicialFunctor s i).map A.interiorImmersion.op :=
  forget_square (A.stackToAmbient_nerve.{w} i hS) (A.interiorCohomology_natural.{w} s i hS)

/-- The comparison with the literal complement on every simplex also
respects the map from relative to ordinary cohomology. -/
@[reassoc] theorem stackForget_levelwise :
    A.stackForget.{w} i hS ≫ (A.interiorLevelwiseIso.{w} s i hS).hom =
      Presentation.Pair.projection s i A.presentationPair ≫
        (simplicialFunctor s i).map A.levelwiseImmersion.op :=
  forget_square (A.stackToAmbient_nerve.{w} i hS) (A.interiorLevelwiseIso_natural.{w} s i hS)

/-- A boundary class in degree k ≥ 0 maps to zero on the open complement. -/
theorem stackForget_injection [Smooth A.groupoid.objects.hom]
    (k : ℤ) (hk : 0 ≤ k) (x : reducedCohomology A.boundary.chains k (by omega)) :
    MHSCat.hom (A.stackForget.{w} (k+1) hS) (A.stackInjection k (by omega) x) = 0 := by
  have hx : A.stackInjection k (by omega) x ∈ (A.stackRelative (k+1)).str.W 0 :=
    (A.stackWeightZeroEquiv k (by omega) x).property
  have h := (MHSCat.hom (A.stackForget.{w} (k+1) hS)).mapW 0 ⟨_, hx, rfl⟩
  rwa [A.interiorStack_vanish.{w} s hS (k+1) (by omega), Submodule.mem_bot] at h

end StackMHS.Boundary.NCAtlas
