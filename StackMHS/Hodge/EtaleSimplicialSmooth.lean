module

public import StackMHS.Hodge.EtaleSimplicialScheme

/-!
# Weight zero without quasi-projectivity

The positive-degree vanishing theorem for smooth schemes suffices to
compute weight zero from analytic components of any simplicial scheme
with smooth levels. Applying this comparison to invariant dense opens
removes quasi-projectivity from the cartesian face criterion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite HomologicalComplex
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open Betti MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) {l n : ℕ}
    (Y : SimplicialObject (SchFT K)) (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)

include sm in
theorem smoothPositiveHigherRows : PositiveHigherRows (sequence s Y l) := by
  intro p q hq
  apply (isZero_weight_iff _ _).mp
  by_cases hp : p ≤ l
  · have := sm p hp
    have hz := (isZero_weight_iff (MHSCat.of (schemeMHS s q (Y _⦋p⦌))) 0).mpr
      (scheme_weightZero s (Y _⦋p⦌) q hq)
    exact hz.of_iso ((weight 0).mapIso (firstPageIso s Y p q hp ≪≫ singleIso s q _))
  · exact (weight 0).map_isZero (isZero_firstPage_of_lt s Y p q (by omega))

/-- The H⁰ row computes W₀ under smoothness of the retained levels alone. -/
def smoothWeightZeroIso (h : n < l) :
    (row s Y 0).homology n ≅ (weight 0).obj (MHSCat.of (simplicialMHS s n Y)) :=
  rowHomologyIso s Y n 0 h ≪≫
    (abutment s Y h).bottomWeightZeroIso (pureBottom s Y l) (smoothPositiveHigherRows s Y sm)

/-- Equivalently, W₀ is the cohomology of functions on the path components. -/
def smoothComponentWeightZeroIso (h : n < l) :
    (componentCochains (Sp.pt s) Y).homology n ≅
      MHSCat.forget.obj ((weight 0).obj ((simplicialFunctor s n).obj (op Y))) :=
  homologyMapIso (componentIso s Y).symm n ≪≫
    mapHomologyIso MHSCat.forget (row s Y 0) n ≪≫
      MHSCat.forget.mapIso (smoothWeightZeroIso s Y sm h)

variable {Y} {X : SimplicialObject (SchFT K)}
    (sm' : ∀ p : ℕ, p ≤ l → Smooth (X _⦋p⦌).π) (f : X ⟶ Y)

@[reassoc]
theorem smoothWeightZeroIso_naturality (h : n < l) :
    homologyMap (rowPull s Y 0 f) n ≫ (smoothWeightZeroIso s X sm' h).hom =
      (smoothWeightZeroIso s Y sm h).hom ≫
        (weight 0).map ((simplicialFunctor s n).map f.op) := by
  unfold smoothWeightZeroIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, rowHomologyIso_naturality,
    Category.assoc, Category.assoc]
  exact congrArg ((rowHomologyIso s Y n 0 h).hom ≫ ·)
    (Abutment.bottomWeightZeroIso_naturality (abutment s Y h) (abutment s X h)
      (pureBottom s Y l) (smoothPositiveHigherRows s Y sm) (abutmentMap s f h)
      (pureBottom s X l) (smoothPositiveHigherRows s X sm'))

@[reassoc]
theorem smoothComponentWeightZeroIso_naturality (h : n < l) :
    homologyMap (componentPull (Sp.pt s) f) n ≫ (smoothComponentWeightZeroIso s X sm' h).hom =
      (smoothComponentWeightZeroIso s Y sm h).hom ≫ MHSCat.forget.map
        ((weight 0).map ((simplicialFunctor s n).map f.op)) := by
  let a := (MHSCat.forget.mapHomologicalComplex _).map (rowPull s Y 0 f)
  have he : componentPull (Sp.pt s) f ≫ (componentIso s X).inv = (componentIso s Y).inv ≫ a := by
    rw [← cancel_epi (componentIso s Y).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← componentIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h₁ : homologyMap (componentPull (Sp.pt s) f) n ≫
      (homologyMapIso (componentIso s X).symm n).hom =
      (homologyMapIso (componentIso s Y).symm n).hom ≫ homologyMap a n := by
    change _ ≫ homologyMap (componentIso s X).inv n =
      homologyMap (componentIso s Y).inv n ≫ _
    rw [← homologyMap_comp, ← homologyMap_comp, he]
  simp only [smoothComponentWeightZeroIso, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (homologyMap a n),
    mapHomologyIso_naturality, Category.assoc]
  erw [← MHSCat.forget.map_comp,
    smoothWeightZeroIso_naturality s sm sm' f h, MHSCat.forget.map_comp]
  rfl

include sm sm' in
theorem isIso_weightZero_of_smooth (h : n < l)
    (hb : ∀ p : ℕ, Function.Bijective (componentMap (Sp.pt s) (f.app (op ⦋p⦌)))) :
    IsIso ((weight 0).map ((simplicialFunctor s n).map f.op)) := by
  have := isIso_componentPull_of_bijective_components _ _ hb
  rw [← isIso_iff_of_reflects_iso _ MHSCat.forget]
  rw [← isIso_comp_left_iff (smoothComponentWeightZeroIso s Y sm h).hom,
    ← smoothComponentWeightZeroIso_naturality s sm sm' f h]
  infer_instance

end StackMHS.Weights.SimplicialTower

namespace StackMHS.Betti.EtaleSimplicial

open Weights.SimplicialTower

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    (pb : ∀ {p : ℕ} (i : Fin (p + 2)),
      IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i))
    [Smooth (Y _⦋0⦌).π] [Etale (source Y)] [Etale (target Y)]

include pb in
/-- No quasi-projectivity is required. Smoothness of the vertex scheme,
étaleness of the two endpoints, and cartesian face squares suffice. -/
theorem weightZero_of_smooth (n : ℕ) (hn : 0 < n) :
    (simplicialMHS s n Y).W 0 = ⊥ := by
  obtain ⟨V, hd, hv, hf⟩ := exists_invariant_finite Y (pb (0 : Fin 2))
  have sm := level_smooth Y pb
  have et := first_face_property Y pb (@Etale) inferInstance
  have := isIso_weightZero_of_smooth s (fun p _ => sm p)
    (fun p _ => restrict_smooth Y sm V hv p) (inclusion Y V hv) (Nat.lt_succ_self n)
    (inclusion_components s Y sm et V hv hd)
  have := restrict_smooth Y sm V hv 0
  have := Weights.FiniteTransfer.vertex_mono s n (restrict_transfer Y et pb V hv hf)
  apply MHSCat.weight_bot_of_weightMono ((simplicialFunctor s n).map (inclusion Y V hv).op)
  exact MHSCat.weight_bot_of_weightMono (vertexRestriction s (restrict Y V hv) n)
    (scheme_weightZero s ((restrict Y V hv) _⦋0⦌) n hn)

end StackMHS.Betti.EtaleSimplicial
