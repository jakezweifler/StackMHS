module

public import StackMHS.Weights.RelativeBisimplicialRow
public import StackMHS.Weights.RelativeBisimplicialDescent
public import StackMHS.Boundary.AtlasSign

/-!
# Relative spectral sequence for the normalization of an NC atlas

Filter the augmented ordered Čech resolution of the invariant divisor by
arity. The ordinary coefficient rows are its actual first-page rows. The
sign projection gives the same homology in MHSCat. The sequence converges
in the stable range to the relative cohomology of the ambient and closed
simplicial schemes, by descent of the finite unramified normalization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Betti StackMHS.Weights
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

open RelativeBisimplicial

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ) {l m n : ℕ}

/-- The augmented normalization Čech diagram in every atlas degree. -/
abbrev normalizationResolution := A.normalization ⋙ SimplicialObject.augmentedCechNerve

/-- The two cutoffs retain atlas simplices through m and branch arities through l+1. -/
abbrev relativeSequence (m l : ℕ) :=
  RelativeBisimplicial.sequence s A.normalizationResolution A.immersion m l

/-- Abutment to the genuine relative cone MHS with no descent input. -/
def relativeAbutment (hl : n < l) (hm : n < m) :
    Abutment (A.relativeSequence s m l) n ((SimplicialPair.cohomology s n).obj (op A.pair)) :=
  cechAbutment s A.normalization A.immersion hl hm

/-- Align the arity indices on the two descriptions of the same simplicial level. -/
def coefficientIso (p q : ℕ) :
    (simplicialFunctor s q).obj (op (level A.normalizationResolution A.ambient p)) ≅
      (A.coefficients s q).obj p := by
  cases p <;> exact Iso.refl _

theorem sum_faces (p q : ℕ) :
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (simplicialFunctor s q).map (A.resolution.δ i).op) =
      MHSCat.ofHom ((A.coefficients s q).branchRow.faceSum (p + 1)) := by
  rw [coefficients_faces]
  change (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • simplicialPull s q (A.resolution.δ i)) =
    (∑ i : Fin (p + 2), Branches.faceSign i • simplicialPull s q (A.resolution.δ i))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

theorem coefficientIso_d (p q : ℕ) :
    (A.coefficientIso s p q).inv ≫ rowD s A.normalizationResolution A.immersion q p =
      (A.coefficients s q).ordinary.d p (p + 1) ≫ (A.coefficientIso s (p + 1) q).inv := by
  rw [HodgeCoefficientDiagram.ordinary_d]
  cases p with
  | zero =>
    rw [coefficients_augmentation]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ p =>
    erw [rowD_succ]
    exact (Category.id_comp _).trans ((A.sum_faces s p q).trans (Category.comp_id _).symm)

variable (m)

/-- In MHSCat the p-th column is Hᵠ of all p-tuples, including repeats. -/
def relativeFirstPageIso (p q : ℕ) (hp : p ≤ l + 1) (hq : q < m) :
    ((A.relativeSequence s m l).page 1).X (p, q) ≅ (A.coefficients s q).obj p :=
  firstPageIso s A.normalizationResolution A.immersion m p q hp hq ≪≫ A.coefficientIso s p q

private theorem compose_row {D : Type*} [Category* D] {T U V T' U' V' : D}
    (e : T ≅ U) (e' : T' ≅ U') (f : U ≅ V) (f' : U' ≅ V')
    {a : T ⟶ T'} {b : U ⟶ U'} {c : V ⟶ V'}
    (h : e.inv ≫ a = b ≫ e'.inv) (k : f.inv ≫ b = c ≫ f'.inv) :
    (e ≪≫ f).inv ≫ a = c ≫ (e' ≪≫ f').inv := by
  rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, h, ← Category.assoc, k, Category.assoc]

/-- All retained horizontal differentials are the actual augmented coface sums. -/
@[reassoc] theorem relativeFirstPage_d (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.relativeFirstPageIso s m p q hp.le hq).inv ≫
        ((A.relativeSequence s m l).page 1).d (p, q) (p + 1, q) =
      (A.coefficients s q).ordinary.d p (p + 1) ≫
        (A.relativeFirstPageIso s m (p + 1) q hp hq).inv :=
  compose_row (firstPageIso s A.normalizationResolution A.immersion m p q hp.le hq)
    (firstPageIso s A.normalizationResolution A.immersion m (p + 1) q hp hq)
    (A.coefficientIso s p q) (A.coefficientIso s (p + 1) q)
    (firstPage_d s A.normalizationResolution A.immersion m p q hp hq) (A.coefficientIso_d s p q)

theorem relativeFirstPage_prev_d (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.relativeFirstPageIso s m (p - 1) q (show p - 1 ≤ l + 1 by omega) hq).inv ≫
        ((A.relativeSequence s m l).page 1).d (p - 1, q) (p, q) =
      (A.coefficients s q).ordinary.d (p - 1) p ≫ (A.relativeFirstPageIso s m p q hp.le hq).inv := by
  cases p with
  | zero =>
    have h₁ : ((A.relativeSequence s m l).page 1).d (0, q) (0, q) = 0 := by
      apply HomologicalComplex.shape
      intro h
      have : (0 : ℤ) + 1 = 0 := h.1
      omega
    have h₂ : (A.coefficients s q).ordinary.d 0 0 = 0 := HomologicalComplex.shape _ _ _ (Nat.succ_ne_zero _)
    erw [h₁, h₂, comp_zero, zero_comp]
  | succ p => exact A.relativeFirstPage_d s m p q (by omega) hq

/-- The actual three-term complexes, including the incoming zero arrow in
column zero, agree strictly below the truncation bound. -/
def relativeScIso (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.coefficients s q).ordinary.sc' (p - 1) p (p + 1) ≅
      ((A.relativeSequence s m l).page 1).sc' (p - 1, q) (p, q) (p + 1, q) :=
  ShortComplex.isoMk
    (A.relativeFirstPageIso s m (p - 1) q (show p - 1 ≤ l + 1 by omega) hq).symm
    (A.relativeFirstPageIso s m p q hp.le hq).symm
    (A.relativeFirstPageIso s m (p + 1) q hp hq).symm
    (A.relativeFirstPage_prev_d s m p q hp hq) (A.relativeFirstPage_d s m p q hp hq)

/-- The full alternating coface complex computes E₁ homology in the indicated
column of every sufficiently long finite tower. -/
def ordinaryHomologyIso (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.coefficients s q).ordinary.homology p ≅ ((A.relativeSequence s m l).page 1).homology (p, q) :=
  (A.coefficients s q).ordinary.homologyIsoSc' (p - 1) p (p + 1)
    (by
      cases p with
      | zero => exact (ComplexShape.up ℕ).prev_eq_self' _ (fun i => Nat.succ_ne_zero i)
      | succ p => exact (ComplexShape.up ℕ).prev_eq' (show p + 1 = p + 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show p + 1 = p + 1 from rfl)) ≪≫
  ShortComplex.homologyMapIso (A.relativeScIso s m p q hp hq) ≪≫
  (((A.relativeSequence s m l).page 1).homologyIsoSc' (p - 1, q) (p, q) (p + 1, q)
    (by
      cases p with
      | zero =>
        apply ComplexShape.prev_eq_self'
        intro i h
        have : (i.1 : ℤ) + 1 = 0 := h.1
        omega
      | succ p =>
        apply ComplexShape.prev_eq'
        simp)
    (by apply ComplexShape.next_eq'; simp)).symm

/-- The sign subcomplex of the actual tuple row computes E₂. -/
def signedHomologyIso (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.coefficients s q).branchRow.cochains.homology p ≅
      ((A.relativeSequence s m l).page 1).homology (p, q) :=
  A.signedRowIso s q p ≪≫ A.ordinaryHomologyIso s m p q hp hq

/-- The signed ordered distinct branches compute the same E₂ term in MHSCat. -/
def distinctHomologyIso (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (A.distinctRow s q).cochains.homology p ≅
      ((A.relativeSequence s m l).page 1).homology (p, q) :=
  A.signHomologyIso s q p ≪≫ A.ordinaryHomologyIso s m p q hp hq

end StackMHS.Boundary.NCAtlas
