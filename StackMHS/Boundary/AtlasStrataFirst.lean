module

public import StackMHS.Boundary.AtlasStrataStack
public import StackMHS.Boundary.AtlasSpectralSequence

/-!
# The first page on the actual stacks of ordered branches

The row is formed from ordinary mixed Hodge structures of the fppf
quotient stacks, using the stack pullbacks along all injections. The
comparison is compatible with the sign action and every face, so the
alternating subcomplex gives the geometric first page and its differential.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe w

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (s : K →+* ℂ) (q : ℤ) (hS : B.Contains (Sp K))

/-- The diagram with ordinary stack cohomology and actual stack pullbacks. -/
def distinctStackRow : BranchRow.{0} where
  obj n := SFTStack.H s q (A.distinctStack.{w} hS n)
  map ι := MHSCat.hom ((SFTStack.ordinary s q).map (A.distinctStackMap.{w} hS ι).op)
  map_refl x := by
    rw [distinctStackMap_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  map_trans ι κ x := by
    rw [← distinctStackMap_trans, op_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- The map to the simplicial model commutes with reindexing. -/
def stackToDistinct : BranchRow.Hom (A.distinctStackRow.{w} s q hS) (A.distinctRow s q) where
  app n := MHSCat.hom (A.distinctStackCohomology.{w} s q hS n).hom
  naturality ι x := DFunLike.congr_fun
    (congrArg MHSCat.hom (A.distinctStackCohomology_natural.{w} s q hS ι)) x

/-- Its inverse, also a map of the branch diagrams. -/
def distinctToStack : BranchRow.Hom (A.distinctRow s q) (A.distinctStackRow.{w} s q hS) where
  app n := MHSCat.hom (A.distinctStackCohomology.{w} s q hS n).inv
  naturality {m n} ι x := by
    have h : MHSCat.ofHom ((A.distinctRow s q).map ι) ≫
        (A.distinctStackCohomology.{w} s q hS n).inv =
      (A.distinctStackCohomology.{w} s q hS m).inv ≫
        (SFTStack.ordinary s q).map (A.distinctStackMap.{w} hS ι).op := by
      erw [← cancel_mono (A.distinctStackCohomology.{w} s q hS n).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.assoc, distinctStackCohomology_natural,
        Iso.inv_hom_id_assoc]
    exact DFunLike.congr_fun (congrArg MHSCat.hom h) x

/-- Comparison on the sign subspaces in mixed Hodge structures. -/
def stackSignedTerm (p : ℕ) :
    (A.distinctRow s q).term p ≅ (A.distinctStackRow.{w} s q hS).term p where
  hom := MHSCat.ofHom ((A.distinctToStack.{w} s q hS).termMap p)
  inv := MHSCat.ofHom ((A.stackToDistinct.{w} s q hS).termMap p)
  hom_inv_id := by
    refine MHSCat.hom_ext (LinearMap.ext (fun x => Subtype.ext ?_))
    exact DFunLike.congr_fun
      (congrArg MHSCat.hom (A.distinctStackCohomology.{w} s q hS p).inv_hom_id) x.val
  inv_hom_id := by
    refine MHSCat.hom_ext (LinearMap.ext (fun x => Subtype.ext ?_))
    exact DFunLike.congr_fun
      (congrArg MHSCat.hom (A.distinctStackCohomology.{w} s q hS p).hom_inv_id) x.val

/-- The signed complexes, including the degree-zero augmentation, agree in MHS. -/
def stackSignedRowIso :
    (A.distinctRow s q).cochains ≅ (A.distinctStackRow.{w} s q hS).cochains :=
  HomologicalComplex.Hom.isoOfComponents (A.stackSignedTerm.{w} s q hS)
    (fun i j _ => (A.distinctToStack.{w} s q hS).cochainsMap.comm i j)

variable (N : ℕ)

/-- The sign subspace of ordinary Hᵠ of the ordered branch stack is
the first page of the actual relative spectral sequence. -/
def stackSignedFirst (p q : ℕ) (h : p + q ≤ N + 1) :
    ((A.signedSequence s N).page 1).X (p,q) ≅ (A.distinctStackRow.{w} s q hS).term p :=
  A.signedFirst s N p q h ≪≫ A.stackSignedTerm.{w} s q hS p

/-- Its differential is the alternating sum of pullbacks on the stacks. -/
theorem stackSignedFirst_d (p q : ℕ) (h : p + q ≤ N) :
    ((A.signedSequence s N).page 1).d (p,q) (p+1,q) ≫
      (A.stackSignedFirst.{w} s hS N (p+1) q (by omega)).hom =
    (A.stackSignedFirst.{w} s hS N p q (by omega)).hom ≫
      MHSCat.ofHom ((A.distinctStackRow.{w} s q hS).differential p) := by
  have he := (A.stackSignedRowIso.{w} s q hS).hom.comm p (p+1)
  erw [BranchRow.cochains_d, BranchRow.cochains_d] at he
  rw [stackSignedFirst, stackSignedFirst, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, signedFirst_d _ _ _ _ _ h, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) he.symm

/-- Second-page identification with cohomology of the signed stack row. -/
def stackSignedSecond (p q : ℕ) (h : p + q ≤ N) :
    ((A.signedSequence s N).page 2).X (p,q) ≅
      (A.distinctStackRow.{w} s q hS).cochains.homology p :=
  A.signedSecond s N p q h ≪≫ HomologicalComplex.homologyMapIso
    (A.stackSignedRowIso.{w} s q hS) p

end StackMHS.Boundary.NCAtlas
