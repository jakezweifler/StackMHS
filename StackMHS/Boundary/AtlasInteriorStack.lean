module

public import StackMHS.Boundary.AtlasInterior
public import StacksFrontier.AlgebraicGeometry.Size.Cutoff
public import StackMHS.Hodge.QuotientNatural
public import StackMHS.Hodge.EtaleSimplicialSmooth

/-!
# Cohomology of the quotient of the open complement

Use the fppf quotient of the invariant open subgroupoid. The comparison
to the simplicial open complement intertwines the actual stack pullback
and restriction on the simplicial scheme. The site need only contain the
base. Finite type places all the relevant schemes in the site.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))

section

include hS

omit [IsSFT A.groupoid.arrows.hom] in
theorem ambient_contains_objects : B.Contains A.groupoid.objects.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact A.groupoid.objects.hom hS

omit [IsSFT A.groupoid.objects.hom] in
theorem ambient_contains_arrows : B.Contains A.groupoid.arrows.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact A.groupoid.arrows.hom hS

theorem interior_contains_objects : B.Contains A.interior.groupoid.objects.left :=
  B.contains_of_isOpenImmersion A.interiorHom.mapObjects.left (A.ambient_contains_objects hS)

theorem interior_contains_arrows : B.Contains A.interior.groupoid.arrows.left :=
  B.contains_of_isOpenImmersion A.interiorHom.mapArrows.left (A.ambient_contains_arrows hS)

end

local notation "hU" => A.ambient_contains_objects hS
local notation "hR" => A.ambient_contains_arrows hS

/-- The algebraic stack quotient of the original atlas. -/
def ambientStack : SFTStack.{w} B (Sp K) hS :=
  SFTStack.quotient.{w} (G := A.groupoid) hS hU hR

/-- The algebraic stack quotient of the complement subgroupoid. -/
def interiorStack : SFTStack.{w} B (Sp K) hS :=
  SFTStack.quotient.{w} (G := A.interior.groupoid) hS
    (A.interior_contains_objects hS) (A.interior_contains_arrows hS)

/-- Morphism of quotient stacks induced by inclusion of the invariant open. -/
def interiorStackMap : A.interiorStack.{w} hS ⟶ A.ambientStack.{w} hS :=
  SFTStack.quotientMap.{w} hS (A.interior_contains_objects hS) (A.interior_contains_arrows hS)
    hU hR A.interiorHom

def ambientCohomology : SFTStack.H s i (A.ambientStack.{w} hS) ≅
    MHSCat.of (simplicialMHS s i A.ambient) :=
  SFTStack.quotientCohomology.{w} (G := A.groupoid) s i hS hU hR

def interiorCohomology : SFTStack.H s i (A.interiorStack.{w} hS) ≅
    MHSCat.of (simplicialMHS s i A.interiorNerve) :=
  SFTStack.quotientCohomology.{w} (G := A.interior.groupoid) s i hS
    (A.interior_contains_objects hS) (A.interior_contains_arrows hS)

@[reassoc] theorem interiorCohomology_natural :
    (SFTStack.ordinary s i).map (A.interiorStackMap.{w} hS).op ≫
        (A.interiorCohomology.{w} s i hS).hom =
      (A.ambientCohomology.{w} s i hS).hom ≫
        (simplicialFunctor s i).map A.interiorImmersion.op :=
  SFTStack.quotientCohomology_natural.{w} s i hS
    (A.interior_contains_objects hS) (A.interior_contains_arrows hS) hU hR A.interiorHom

/-- Compute with the literal complements of the pulled-back divisor. -/
def interiorLevelwiseIso : SFTStack.H s i (A.interiorStack.{w} hS) ≅
    MHSCat.of (simplicialMHS s i A.levelwiseInterior) :=
  A.interiorCohomology.{w} s i hS ≪≫
    (simplicialFunctor s i).mapIso A.interiorNerveIso.symm.op

@[reassoc] theorem interiorLevelwiseIso_natural :
    (SFTStack.ordinary s i).map (A.interiorStackMap.{w} hS).op ≫
        (A.interiorLevelwiseIso.{w} s i hS).hom =
      (A.ambientCohomology.{w} s i hS).hom ≫
        (simplicialFunctor s i).map A.levelwiseImmersion.op := by
  change _ ≫ (A.interiorCohomology.{w} s i hS).hom ≫
    (simplicialFunctor s i).map A.interiorNerveIso.inv.op = _
  erw [← Category.assoc, interiorCohomology_natural, Category.assoc, ← Functor.map_comp]
  have e : A.interiorNerveIso.inv ≫ A.interiorImmersion = A.levelwiseImmersion := by
    rw [← A.interiorNerveIso_imm, Iso.inv_hom_id_assoc]
  exact congrArg ((A.ambientCohomology.{w} s i hS).hom ≫ ·)
    (congrArg (simplicialFunctor s i).map (congrArg Quiver.Hom.op e))

theorem interiorNerve_etale {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    Etale (A.interiorNerve.map f).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (A.interior_cartesian f)) (A.ambient_etale f)

variable [Smooth A.groupoid.objects.hom]

theorem interiorNerve_vanish (q : ℕ) (hq : 0 < q) :
    (simplicialMHS s q A.interiorNerve).W 0 = ⊥ := by
  have : Smooth (A.interiorNerve _⦋0⦌).π := A.interiorNerve_smooth 0
  have : Etale (A.interiorNerve.δ (0 : Fin 2)).hom :=
    A.interiorNerve_etale (SimplexCategory.δ (0 : Fin 2)).op
  have : Etale (A.interiorNerve.δ (1 : Fin 2)).hom :=
    A.interiorNerve_etale (SimplexCategory.δ (1 : Fin 2)).op
  exact EtaleSimplicial.weightZero_of_smooth s A.interiorNerve
    (face_square A.interior.groupoid) q hq

/-- Positive-degree weight zero vanishes on this quotient even without
a separate proof of separatedness of the algebraic stack. -/
theorem interiorStack_vanish (q : ℤ) (hq : 0 < q) :
    (SFTStack.H s q (A.interiorStack.{w} hS)).str.W 0 = ⊥ := by
  lift q to ℕ using hq.le
  exact MHSCat.weight_bot_of_weightMono (A.interiorCohomology.{w} s q hS).hom
    (A.interiorNerve_vanish s q (by omega))

end StackMHS.Boundary.NCAtlas
