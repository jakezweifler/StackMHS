module

public import StackMHS.Boundary.AtlasCoefficientsPieces
public import StackMHS.Boundary.AtlasCoefficients

/-!
# The ordered distinct simplicial branch spaces

Restrict the full diagram to the distinct pieces. Every atlas transition
is Cartesian on these opens. Each injection of labels gives a simplicial
map which on every chart is the geometric selection of distinct branches.
The resulting morphism of cohomology rows in MHS is restriction to these
opens.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace StackMHS.Boundary.NCAtlas

open Ordered

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] {l m n : ℕ}

scoped instance mono_distinctIncl_app (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Mono ((A.distinctIncl n).app i) := SFT.mono_of_hom _

scoped instance mono_distinctIncl (n : ℕ) : Mono (A.distinctIncl n) :=
  NatTrans.mono_of_mono_app _

theorem distinct_le (ι : Fin m ↪ Fin n) (i : SimplexCategoryᵒᵖ) :
    A.pieceOpen n none i ≤ ((A.fullPull ι).app i).hom ⁻¹ᵁ A.pieceOpen m none i := by
  intro x hx
  change (A.arityIso m i).hom (((A.fullPull ι).app i).hom x) ∈ distinctOpen (A.branchAt i) m
  rw [← Scheme.Hom.comp_apply, arityIso_pull]
  exact distinct_le_preimage _ ι hx

def distinctPullApp (ι : Fin m ↪ Fin n) (i : SimplexCategoryᵒᵖ) :
    (A.distinctLevel n).obj i ⟶ (A.distinctLevel m).obj i :=
  ((A.fullPull ι).app i).openSub _ _ (A.distinct_le ι i)

@[reassoc] theorem distinctPullApp_incl (ι : Fin m ↪ Fin n) (i : SimplexCategoryᵒᵖ) :
    A.distinctPullApp ι i ≫ (A.distinctIncl m).app i =
      (A.distinctIncl n).app i ≫ (A.fullPull ι).app i :=
  SFT.Hom.openSub_imm _ _ _ (A.distinct_le ι i)

/-- Restriction along an injection, as a simplicial map of distinct loci. -/
def distinctPull (ι : Fin m ↪ Fin n) : A.distinctLevel n ⟶ A.distinctLevel m where
  app := A.distinctPullApp ι
  naturality i j f := by
    rw [← cancel_mono ((A.distinctIncl m).app j), Category.assoc, Category.assoc,
      (A.distinctIncl m).naturality, distinctPullApp_incl, distinctPullApp_incl_assoc,
      (A.distinctIncl n).naturality_assoc, (A.fullPull ι).naturality]

@[reassoc (attr := simp)] theorem distinctPull_incl (ι : Fin m ↪ Fin n) :
    A.distinctPull ι ≫ A.distinctIncl m = A.distinctIncl n ≫ A.fullPull ι :=
  NatTrans.ext (funext (A.distinctPullApp_incl ι))

theorem distinctPull_refl (n : ℕ) :
    A.distinctPull (Function.Embedding.refl (Fin n)) = 𝟙 _ := by
  rw [← cancel_mono (A.distinctIncl n), distinctPull_incl, Category.id_comp]
  change A.distinctIncl n ≫ A.fullPull (id : Fin n → Fin n) = _
  rw [fullPull_id, Category.comp_id]

theorem distinctPull_trans (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n) :
    A.distinctPull κ ≫ A.distinctPull ι = A.distinctPull (ι.trans κ) := by
  rw [← cancel_mono (A.distinctIncl l), Category.assoc, distinctPull_incl,
    distinctPull_incl_assoc, distinctPull_incl, fullPull_comp]
  rfl

/-- The simplicial distinct piece really is the open of ordered distinct branches. -/
def distinctIso (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    ((A.distinctLevel n).obj i).X ≅ (distinctOpen (A.branchAt i) n).toScheme :=
  (A.arityIso n i).hom.preimageIso (distinctOpen (A.branchAt i) n)

@[reassoc] theorem distinctIso_ι (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    (A.distinctIso n i).hom ≫ (distinctOpen (A.branchAt i) n).ι =
      ((A.distinctIncl n).app i).hom ≫ (A.arityIso n i).hom :=
  Scheme.Hom.preimageIso_hom_ι _ _

@[reassoc] theorem distinctIso_chart (n : ℕ)
    {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    ((A.distinctLevel n).map f).hom ≫ (A.distinctIso n j).hom =
      (A.distinctIso n i).hom ≫ transport (A.transitionSquare f) n := by
  rw [← cancel_mono (distinctOpen (A.branchAt j) n).ι, Category.assoc, Category.assoc,
    transport_ι, distinctIso_ι_assoc, distinctIso_ι, ← Category.assoc, ← SFT.comp_hom,
    (A.distinctIncl n).naturality, SFT.comp_hom, Category.assoc, arityIso_chart]

@[reassoc] theorem distinctIso_pull (ι : Fin m ↪ Fin n) (i : SimplexCategoryᵒᵖ) :
    ((A.distinctPull ι).app i).hom ≫ (A.distinctIso m i).hom =
      (A.distinctIso n i).hom ≫ select (A.branchAt i) ι := by
  rw [← cancel_mono (distinctOpen (A.branchAt i) m).ι, Category.assoc, Category.assoc,
    select_ι, distinctIso_ι_assoc, distinctIso_ι, ← Category.assoc, ← SFT.comp_hom,
    ← NatTrans.comp_app, distinctPull_incl, NatTrans.comp_app, SFT.comp_hom, Category.assoc,
    arityIso_pull]

variable (s : K →+* ℂ) (q : ℤ)

/-- Cohomology of the ordered distinct schemes, after descent in the atlas direction. -/
def distinctRow : BranchRow.{0} where
  obj n := (Betti.simplicialFunctor s q).obj (op (A.distinctLevel n))
  map f := MHSCat.hom ((Betti.simplicialFunctor s q).map (A.distinctPull f).op)
  map_refl x := by rw [distinctPull_refl, op_id, (Betti.simplicialFunctor s q).map_id]; rfl
  map_trans f g x := by
    rw [← distinctPull_trans, op_comp, (Betti.simplicialFunctor s q).map_comp]
    rfl

/-- Restriction to the actual distinct opens, in mixed Hodge structures. -/
def restrictRow : BranchRow.Hom (A.coefficients s q).branchRow (A.distinctRow s q) where
  app n := Betti.simplicialPull s q (A.distinctIncl n)
  naturality ι x := by
    have h := congrArg (fun k => (Betti.simplicialFunctor s q).map k.op) (A.distinctPull_incl ι)
    simp only [op_comp, (Betti.simplicialFunctor s q).map_comp] at h
    exact DFunLike.congr_fun (congrArg MHSCat.hom h.symm) x

theorem restrictRow_app (n : ℕ) :
    (A.restrictRow s q).app n = Betti.simplicialPull s q (A.distinctIncl n) := rfl

/-- The differential on sign subspaces is the alternating sum of deletions. -/
theorem distinctRow_differential (x : (A.distinctRow s q).alternating n) :
    ((A.distinctRow s q).differential n x).val =
      ∑ i : Fin (n + 1), Branches.faceSign i •
        Betti.simplicialPull s q (A.distinctPull i.succAboveEmb) x.val :=
  (A.distinctRow s q).differential_apply x

end StackMHS.Boundary.NCAtlas
