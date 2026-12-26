module

public import StackMHS.Weights.ConvergenceCellSimplicialBounds

/-!
# The first two weights of simplicial cohomology

For smooth quasi-projective levels through l and n < l, the first two
weight grades of Hⁿ are naturally computed by alternating cochains of
levelwise H⁰ and of grᵂ₁ H¹. They describe W₁ Hⁿ as an extension, with
no choice of a splitting. See Deligne, Théorie de Hodge III, §8.1.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open HomologicalComplex MHSCat

variable {K : Type} [Field K] [Geo.Mixed] {l n : ℕ} (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))

/-- The alternating coface complex of the weight-w graded pieces of Hᵠ. -/
abbrev gradedRow (w : ℤ) (q : ℕ) : CochainComplex MHSCat.{0} ℕ :=
  ((grWeight w).mapHomologicalComplex _).obj (row s Y q)

/-- Explicit signs of the induced differential on the graded pieces. -/
theorem gradedRow_d (w : ℤ) (p q : ℕ) :
    (gradedRow s Y w q).d p (p + 1) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        (grWeight w).map ((schemeFunctor s q).map (Y.δ i).op) := by
  change (grWeight w).map ((row s Y q).d p (p + 1)) = _
  rw [row_d]
  erw [Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Functor.map_zsmul]
  rfl

/-- The pullback along a map of simplicial schemes, term by term. -/
abbrev gradedRowPull (w : ℤ) (q : ℕ) (f : X ⟶ Y) :
    gradedRow s Y w q ⟶ gradedRow s X w q :=
  ((grWeight w).mapHomologicalComplex _).map (rowPull s Y q f)

/-- Taking a weight grade commutes with the comparison of row cohomology
with E₂. This part requires no bounds on the weights. -/
def gradedRowHomologyIso (w : ℤ) (p q : ℕ) (hp : p < l) :
    (gradedRow s Y w q).homology p ≅
      (grWeight w).obj (((sequence s Y l).page 1).homology (p, q)) :=
  mapHomologyIso (grWeight w) (row s Y q) p ≪≫
    (grWeight w).mapIso (rowHomologyIso s Y p q hp)

@[reassoc]
theorem gradedRowHomologyIso_naturality (w : ℤ) (p q : ℕ) (hp : p < l) (f : X ⟶ Y) :
    homologyMap (gradedRowPull s Y w q f) p ≫ (gradedRowHomologyIso s X w p q hp).hom =
      (gradedRowHomologyIso s Y w p q hp).hom ≫
        (grWeight w).map (homologyMap ((sequenceMap s f l).hom 1) (p, q)) := by
  have e : homologyMap (gradedRowPull s Y w q f) p ≫
      (mapHomologyIso (grWeight w) (row s X q) p).hom =
      (mapHomologyIso (grWeight w) (row s Y q) p).hom ≫
        (grWeight w).map (homologyMap (rowPull s Y q f) p) :=
    mapHomologyIso_naturality (grWeight w) (rowPull s Y q f) p
  simp only [gradedRowHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, e, Category.assoc, Category.assoc, ← Functor.map_comp,
    rowHomologyIso_naturality, Functor.map_comp]

variable (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π)
  (sm' : ∀ p : ℕ, p ≤ l → Smooth (X _⦋p⦌).π)
  (qp' : ∀ p : ℕ, p ≤ l → IsQuasiProjective (X _⦋p⦌).π)
  (h : n < l)

/-- The weight k grade of degree n comes from the k-th row for k = 0, 1. -/
def lowGrWeightIso (k : ℕ) (hk : k ≤ 1) (hkn : k ≤ n) :
    (gradedRow s Y k k).homology (n - k) ≅
      (grWeight k).obj (MHSCat.of (simplicialMHS s n Y)) :=
  gradedRowHomologyIso s Y k (n - k) k (show n - k < l by omega) ≪≫
    (abutment s Y h).lowGrWeightIso (rowBounds s Y sm qp) hk hkn

@[reassoc]
theorem lowGrWeightIso_naturality (k : ℕ) (hk : k ≤ 1) (hkn : k ≤ n) (f : X ⟶ Y) :
    homologyMap (gradedRowPull s Y k k f) (n - k) ≫ (lowGrWeightIso s X sm' qp' h k hk hkn).hom =
      (lowGrWeightIso s Y sm qp h k hk hkn).hom ≫
        (grWeight k).map ((simplicialFunctor s n).map (Quiver.Hom.op f)) := by
  simp only [lowGrWeightIso, Iso.trans_hom]
  rw [← Category.assoc, gradedRowHomologyIso_naturality, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (Abutment.lowGrWeightIso_naturality (abutment s Y h)
    (abutment s X h) (rowBounds s Y sm qp) hk hkn (abutmentMap s f h) (rowBounds s X sm' qp'))

/-- Degree zero has no grade of weight one, without geometric restrictions. -/
theorem isZero_grWeightOne_zero :
    IsZero ((grWeight 1).obj (MHSCat.of (simplicialMHS s 0 Y))) := by
  obtain ⟨hl, hu⟩ := simplicial_weight_bounds s 0 Y
  exact (WeightsBetween.of_bounds (X := MHSCat.of (simplicialMHS s 0 Y))
    (a := 0) (b := 0) hl (by simpa only [mul_zero] using hu)) 1 (.inr (by decide))

section FirstExtension

variable {A B V A' B' V' : MHSCat.{0}} (e₀ : A ≅ (weight 0).obj V)
  (e₁ : B ≅ (grWeight 1).obj V) (e₀' : A' ≅ (weight 0).obj V')
  (e₁' : B' ≅ (grWeight 1).obj V')

/-- Express the natural weight-one sequence using any chosen models of
its two end terms. -/
abbrev firstExtension : ShortComplex MHSCat.{0} :=
  ShortComplex.mk (e₀.hom ≫ (weightInclusion (show 0 ≤ 1 by decide)).app V)
    ((grWeightπ 1).app V ≫ e₁.inv) (by
      rw [Category.assoc, ← Category.assoc ((weightInclusion _).app V)]
      have hz : (weightInclusion (show 0 ≤ 1 by decide)).app V ≫ (grWeightπ 1).app V = 0 :=
        (weightSequence 1 V).zero
      rw [hz, zero_comp, comp_zero])

omit [Geo.Mixed] in
theorem firstExtension_shortExact : (firstExtension e₀ e₁).ShortExact := by
  apply ShortComplex.shortExact_of_iso _ (weightSequence_shortExact 1 V)
  exact ShortComplex.isoMk e₀.symm (Iso.refl _) e₁.symm
    ((e₀.inv_hom_id_assoc ((weightInclusion (show 0 ≤ 1 by decide)).app V)).trans
      (Category.comp_id _).symm)
    (Category.id_comp ((grWeightπ 1).app V ≫ e₁.inv))

def firstExtensionMap (a : A ⟶ A') (u : V ⟶ V') (b : B ⟶ B')
    (ha : a ≫ e₀'.hom = e₀.hom ≫ (weight 0).map u)
    (hb : b ≫ e₁'.hom = e₁.hom ≫ (grWeight 1).map u) :
    firstExtension e₀ e₁ ⟶ firstExtension e₀' e₁' := by
  refine ShortComplex.homMk a ((weight 1).map u) b ?_ ?_
  · change a ≫ e₀'.hom ≫ _ = (e₀.hom ≫ _) ≫ _
    rw [← Category.assoc, ha, Category.assoc, Category.assoc, (weightInclusion _).naturality]
  · change _ ≫ (grWeightπ 1).app _ ≫ e₁'.inv = ((grWeightπ 1).app _ ≫ e₁.inv) ≫ b
    rw [← cancel_mono e₁'.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.assoc, hb, Category.assoc, Iso.inv_hom_id_assoc,
      (grWeightπ 1).naturality]

end FirstExtension

variable (hn : 1 ≤ n)

/-- The extension between the cohomology of the H⁰ row and that of
the grᵂ₁ H¹ row. Its middle term is the geometric W₁ of total Hⁿ. -/
abbrev weightOneSequence : ShortComplex MHSCat.{0} :=
  firstExtension (smoothRowWeightZeroIso s Y sm qp h) (lowGrWeightIso s Y sm qp h 1 le_rfl hn)

theorem weightOneSequence_shortExact : (weightOneSequence s Y sm qp h hn).ShortExact :=
  firstExtension_shortExact _ _

/-- Naturality of both arrows of the short exact sequence. -/
def weightOneSequencePull (f : X ⟶ Y) :
    weightOneSequence s Y sm qp h hn ⟶ weightOneSequence s X sm' qp' h hn :=
  firstExtensionMap _ _ _ _ (homologyMap (rowPull s Y 0 f) n)
    ((simplicialFunctor s n).map (Quiver.Hom.op f))
    (homologyMap (gradedRowPull s Y 1 1 f) (n - 1))
    (smoothRowWeightZeroIso_naturality s f sm sm' qp qp' h)
    (lowGrWeightIso_naturality s Y sm qp sm' qp' h 1 le_rfl hn f)

end StackMHS.Weights.SimplicialTower
