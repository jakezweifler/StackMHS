module

public import StackMHS.Boundary.AtlasStrataPresentation
public import StackMHS.Boundary.AtlasInteriorStack
public import StackMHS.Geometry.QuotientFunctor

/-!
# Ordered strata as algebraic quotient stacks

Take the actual fppf quotient of the étale presentation of each ordered
stratum. Its ordinary cohomology, independent of the chosen presentation
of the quotient, identifies with the simplicial term of the resolution.
The comparison respects all face and permutation maps. The site need
only contain the ground field spectrum.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (s : K →+* ℂ) (q : ℤ) (hS : B.Contains (Sp K))
    {l m n : ℕ}

include hS in
theorem distinct_contains_objects (n : ℕ) :
    B.Contains (A.distinctPresentation n).groupoid.objects.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    (A.distinctPresentation n).groupoid.objects.hom hS

include hS in
theorem distinct_contains_arrows (n : ℕ) :
    B.Contains (A.distinctPresentation n).groupoid.arrows.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    (A.distinctPresentation n).groupoid.arrows.hom hS

/-- The quotient stack of the ordered stratum. -/
def distinctStack (n : ℕ) : SFTStack.{w} B (Sp K) hS :=
  SFTStack.quotient.{w} (G := (A.distinctPresentation n).groupoid) hS
    (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)

/-- Reindex the ordered distinct branches by an injection. -/
def distinctStackMap (ι : Fin m ↪ Fin n) :
    A.distinctStack.{w} hS n ⟶ A.distinctStack.{w} hS m :=
  SFTStack.quotientMap.{w} hS
    (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)
    (A.distinct_contains_objects hS m) (A.distinct_contains_arrows hS m) (A.distinctReindex ι)

theorem distinctStackMap_refl (n : ℕ) :
    A.distinctStackMap.{w} hS (Function.Embedding.refl (Fin n)) = 𝟙 _ := by
  rw [distinctStackMap, distinctReindex_refl]
  exact SFTStack.quotientMap_id.{w} hS _ _

theorem distinctStackMap_trans (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n) :
    A.distinctStackMap.{w} hS κ ≫ A.distinctStackMap.{w} hS ι =
      A.distinctStackMap.{w} hS (ι.trans κ) := by
  rw [distinctStackMap, distinctStackMap, distinctStackMap, distinctReindex_trans]
  exact (SFTStack.quotientMap_comp.{w} hS _ _ _ _ _ _ (A.distinctReindex κ)
    (A.distinctReindex ι)).symm

/-- The common ambient point of the ordered tuple. -/
def distinctStackProjection (n : ℕ) :
    A.distinctStack.{w} hS n ⟶ A.ambientStack.{w} hS :=
  SFTStack.quotientMap.{w} hS
    (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)
    (A.ambient_contains_objects hS) (A.ambient_contains_arrows hS) (A.distinctProjection n)

/-- Cohomology of the quotient in its étale presentation. -/
def distinctQuotientCohomology (n : ℕ) :
    SFTStack.H s q (A.distinctStack.{w} hS n) ≅
      GroupoidBetti.cohomology s q (A.distinctPresentation n).groupoid :=
  SFTStack.quotientCohomology.{w} (G := (A.distinctPresentation n).groupoid) s q hS
    (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)

@[reassoc] theorem distinctQuotientCohomology_natural (ι : Fin m ↪ Fin n) :
    (SFTStack.ordinary s q).map (A.distinctStackMap.{w} hS ι).op ≫
        (A.distinctQuotientCohomology.{w} s q hS n).hom =
      (A.distinctQuotientCohomology.{w} s q hS m).hom ≫ GroupoidBetti.pull s q (A.distinctReindex ι) :=
  SFTStack.quotientCohomology_natural.{w} s q hS
    (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)
    (A.distinct_contains_objects hS m) (A.distinct_contains_arrows hS m) (A.distinctReindex ι)

/-- The cohomology of the actual quotient stack is the term used in
the signed branch diagram before taking the sign subspace. -/
def distinctStackCohomology (n : ℕ) :
    SFTStack.H s q (A.distinctStack.{w} hS n) ≅ (A.distinctRow s q).obj n :=
  A.distinctQuotientCohomology.{w} s q hS n ≪≫ A.distinctPresentationCohomology s q n

@[reassoc] theorem distinctStackCohomology_natural (ι : Fin m ↪ Fin n) :
    (SFTStack.ordinary s q).map (A.distinctStackMap.{w} hS ι).op ≫
        (A.distinctStackCohomology.{w} s q hS n).hom =
      (A.distinctStackCohomology.{w} s q hS m).hom ≫ MHSCat.ofHom ((A.distinctRow s q).map ι) := by
  rw [distinctStackCohomology, distinctStackCohomology, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, distinctQuotientCohomology_natural, Category.assoc,
    distinctPresentationCohomology_natural, Category.assoc]

theorem distinctStack_vanish [Smooth A.groupoid.objects.hom] (n : ℕ) (hq : 0 < q) :
    (SFTStack.H s q (A.distinctStack.{w} hS n)).str.W 0 = ⊥ := by
  lift q to ℕ using hq.le
  exact MHSCat.weight_bot_of_weightMono (A.distinctStackCohomology.{w} s q hS n).hom
    (A.distinct_vanish s n q (by omega))

end StackMHS.Boundary.NCAtlas
