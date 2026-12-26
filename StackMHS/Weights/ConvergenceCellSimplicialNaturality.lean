module

public import StackMHS.Weights.ConvergenceCellSimplicialMap
public import StackMHS.Weights.ConvergenceCellSimplicialComponents

/-!
# Naturality of the row computations of simplicial weights

Under a morphism of simplicial schemes the alternating coface comparison
is compatible with the map of spectral sequences in the stable range.
In particular, the computation of W₀ by components for levelwise smooth
quasi-projective schemes commutes with arbitrary simplicial pullbacks, as
does the computation of all weight grades for smooth projective levels.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

section Squares

variable {D : Type*} [Category* D] {A B A' B' : D} (u : A ≅ B) (v : A' ≅ B')
  (a : A ⟶ A') (b : B ⟶ B')

private theorem inv_natural (h : a ≫ v.hom = u.hom ≫ b) :
    b ≫ v.inv = u.inv ≫ a := by
  rw [← cancel_epi u.hom, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

private theorem comp_natural {E E' : D} (w : B ≅ E) (z : B' ≅ E') (e : E ⟶ E')
    (h : a ≫ v.hom = u.hom ≫ b) (h' : b ≫ z.hom = w.hom ≫ e) :
    a ≫ (v ≪≫ z).hom = (u ≪≫ w).hom ≫ e := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h, Category.assoc, h', Category.assoc]

variable [Abelian D]

private theorem homology_natural {S T S' T' : ShortComplex D} (u : S ≅ T) (v : S' ≅ T')
    (a : S ⟶ S') (b : T ⟶ T') (h : a ≫ v.hom = u.hom ≫ b) :
    ShortComplex.homologyMap a ≫ (ShortComplex.homologyMapIso v).hom =
      (ShortComplex.homologyMapIso u).hom ≫ ShortComplex.homologyMap b := by
  change ShortComplex.homologyMap a ≫ ShortComplex.homologyMap v.hom =
    ShortComplex.homologyMap u.hom ≫ ShortComplex.homologyMap b
  rw [← ShortComplex.homologyMap_comp, h, ShortComplex.homologyMap_comp]

open HomologicalComplex

private theorem sc_natural {ι : Type*} {c : ComplexShape ι}
    {L M : HomologicalComplex D c} (g : L ⟶ M) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) :
    homologyMap g j ≫ (M.homologyIsoSc' i j k hi hk).hom =
      (L.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' D c i j k).map g) := by
  subst i k
  rw [homologyIsoSc'_eq_refl, homologyIsoSc'_eq_refl, Iso.refl_hom, Iso.refl_hom,
    Category.comp_id, Category.id_comp]
  rfl

end Squares

variable {K : Type} [Field K] [Geo.Mixed] {l n : ℕ} (s : K →+* ℂ)
  {X Y : SimplicialObject (SchFT K)} (f : X ⟶ Y)

open HomologicalComplex

theorem firstPageIso_inv_naturality (p q : ℕ) (hp : p ≤ l) :
    (rowPull s Y q f).f p ≫ (firstPageIso s X p q hp).inv =
      (firstPageIso s Y p q hp).inv ≫ ((sequenceMap s f l).hom 1).f (p, q) :=
  inv_natural (firstPageIso s Y p q hp) (firstPageIso s X p q hp) _ _
    (firstPageIso_naturality s f p q hp)

theorem rowScIso_naturality (p q : ℕ) (hp : p < l) :
    (shortComplexFunctor' _ _ (p - 1) p (p + 1)).map (rowPull s Y q f) ≫
        (rowScIso s X p q hp).hom =
      (rowScIso s Y p q hp).hom ≫
        (shortComplexFunctor' _ _ (p - 1, q) (p, q) (p + 1, q)).map ((sequenceMap s f l).hom 1) := by
  ext : 1
  · exact firstPageIso_inv_naturality s f (p - 1) q (show p - 1 ≤ l by omega)
  · exact firstPageIso_inv_naturality s f p q hp.le
  · exact firstPageIso_inv_naturality s f (p + 1) q hp

/-- The E₁-homology comparison is natural even before any purity hypothesis. -/
@[reassoc]
theorem rowHomologyIso_naturality (p q : ℕ) (hp : p < l) :
    homologyMap (rowPull s Y q f) p ≫ (rowHomologyIso s X p q hp).hom =
      (rowHomologyIso s Y p q hp).hom ≫ homologyMap ((sequenceMap s f l).hom 1) (p, q) := by
  unfold rowHomologyIso
  refine comp_natural _ _ _ _ _ _ _ (sc_natural (rowPull s Y q f) _ p _ _ _) ?_
  refine comp_natural _ _ _ _ _ _ _
    (homology_natural _ _ _ _ (rowScIso_naturality s f p q hp)) ?_
  exact inv_natural _ _ _ _ (sc_natural ((sequenceMap s f l).hom 1) _ (p, q) _ _ _)

variable (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (sm' : ∀ p : ℕ, p ≤ l → Smooth (X _⦋p⦌).π)

section Projective

variable (pr : ∀ p : ℕ, p ≤ l → IsProjective (Y _⦋p⦌).π)
  (pr' : ∀ p : ℕ, p ≤ l → IsProjective (X _⦋p⦌).π)

@[reassoc]
theorem rowGrWeightIso_naturality (h : n < l) (q : ℕ) (hq : q ≤ n) :
    homologyMap (rowPull s Y q f) (n - q) ≫ (rowGrWeightIso s X sm' pr' h q hq).hom =
      (rowGrWeightIso s Y sm pr h q hq).hom ≫
        (MHSCat.grWeight q).map ((simplicialFunctor s n).map (Quiver.Hom.op f)) := by
  refine comp_natural _ _ _ _ _ _ _ (rowHomologyIso_naturality s f (n - q) q
    (show n - q < l by omega)) ?_
  exact Abutment.grWeightIso_naturality (abutment s Y h) (abutment s X h) (abutmentMap s f h)
    (pureRows_of_smooth_projective s Y sm pr) (pureRows_of_smooth_projective s X sm' pr') q hq

@[reassoc]
theorem rowWeightZeroIso_naturality (h : n < l) :
    homologyMap (rowPull s Y 0 f) n ≫ (rowWeightZeroIso s X sm' pr' h).hom =
      (rowWeightZeroIso s Y sm pr h).hom ≫
        (MHSCat.weight 0).map ((simplicialFunctor s n).map (Quiver.Hom.op f)) := by
  refine comp_natural _ _ _ _ _ _ _ (rowHomologyIso_naturality s f n 0 h) ?_
  exact Abutment.weightZeroIso_naturality (abutment s Y h) (abutment s X h) (abutmentMap s f h)
    (pureRows_of_smooth_projective s Y sm pr) (pureRows_of_smooth_projective s X sm' pr')

end Projective

variable (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π)
  (qp' : ∀ p : ℕ, p ≤ l → IsQuasiProjective (X _⦋p⦌).π)

@[reassoc]
theorem smoothRowWeightZeroIso_naturality (h : n < l) :
    homologyMap (rowPull s Y 0 f) n ≫ (smoothRowWeightZeroIso s X sm' qp' h).hom =
      (smoothRowWeightZeroIso s Y sm qp h).hom ≫
        (MHSCat.weight 0).map ((simplicialFunctor s n).map (Quiver.Hom.op f)) := by
  refine comp_natural _ _ _ _ _ _ _ (rowHomologyIso_naturality s f n 0 h) ?_
  exact Abutment.bottomWeightZeroIso_naturality (abutment s Y h) (abutment s X h)
    (pureBottom s Y l) (positiveHigherRows s Y sm qp) (abutmentMap s f h)
    (pureBottom s X l) (positiveHigherRows s X sm' qp')

/-- A categorical form of the π₀ computation of W₀. -/
def componentWeightZeroIso (Y : SimplicialObject (SchFT K))
    (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
    (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π) (h : n < l) :
    (componentCochains (Sp.pt s) Y).homology n ≅
      MHSCat.forget.obj ((MHSCat.weight 0).obj ((simplicialFunctor s n).obj (op Y))) :=
  HomologicalComplex.homologyMapIso (componentIso s Y).symm n ≪≫
    mapHomologyIso MHSCat.forget (row s Y 0) n ≪≫
      MHSCat.forget.mapIso (smoothRowWeightZeroIso s Y sm qp h)

@[reassoc]
theorem componentWeightZeroIso_naturality (h : n < l) :
    homologyMap (componentPull (Sp.pt s) f) n ≫ (componentWeightZeroIso s X sm' qp' h).hom =
      (componentWeightZeroIso s Y sm qp h).hom ≫ MHSCat.forget.map
        ((MHSCat.weight 0).map ((simplicialFunctor s n).map (Quiver.Hom.op f))) := by
  let a := (MHSCat.forget.mapHomologicalComplex _).map (rowPull s Y 0 f)
  have h₁ : homologyMap (componentPull (Sp.pt s) f) n ≫
      (homologyMapIso (componentIso s X).symm n).hom =
      (homologyMapIso (componentIso s Y).symm n).hom ≫ homologyMap a n := by
    change _ ≫ homologyMap (componentIso s X).inv n =
      homologyMap (componentIso s Y).inv n ≫ _
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (homologyMap · n) (inv_natural _ _ _ _ (componentIso_naturality s Y f))
  refine comp_natural _ _ _ _ _ _ _ h₁ ?_
  refine comp_natural _ _ _ _ _ _ _ (mapHomologyIso_naturality MHSCat.forget
    (rowPull s Y 0 f) n) ?_
  exact (MHSCat.forget.map_comp _ _).symm.trans
    ((congrArg MHSCat.forget.map (smoothRowWeightZeroIso_naturality s f sm sm' qp qp' h)).trans
      (MHSCat.forget.map_comp _ _))

/-- The linear equivalence itself commutes with actual pullback on W₀. -/
theorem componentWeightZeroEquiv_naturality (h : n < l)
    (x : (componentCochains (Sp.pt s) Y).homology n) :
    componentWeightZeroEquiv s X sm' qp' h (homologyMap (componentPull (Sp.pt s) f) n x) =
      (simplicialPull s n f).weightMap 0 (componentWeightZeroEquiv s Y sm qp h x) :=
  ConcreteCategory.congr_hom (componentWeightZeroIso_naturality s f sm sm' qp qp' h) x

include sm sm' qp qp' in
/-- Any simplicial comparison inducing Betti descent in degree n induces
an isomorphism on π₀ cohomology in that degree. -/
theorem isIso_componentPull_of_bijective (h : n < l)
    (hf : Function.Bijective (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ n f)) :
    IsIso (homologyMap (componentPull (Sp.pt s) f) n) := by
  have := (simplicial_isIso_iff s n f).mpr hf
  let e := componentWeightZeroIso s X sm' qp' h
  rw [← Category.comp_id (homologyMap (componentPull (Sp.pt s) f) n),
    ← e.hom_inv_id, ← Category.assoc, componentWeightZeroIso_naturality s f sm sm' qp qp' h]
  infer_instance

end StackMHS.Weights.SimplicialTower
