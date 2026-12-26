module

public import StackMHS.Weights.Map
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Weights on an abutment of a first-quadrant spectral sequence

In total degree n, write the increasing filtration in the order of rows q,
so that its successive quotients have bidegree (n − q, q). We use page n + 2
for the stable diagonal. Its incoming and outgoing differentials necessarily
vanish by the shape of a first-quadrant spectral sequence.

`Abutment` is **input** to the comparison. It specifies a finite exhaustive
filtration by subobjects with the prescribed quotients. It makes no assumption
that this filtration agrees with the intrinsic weights. The pure-row theorem
identifies the intrinsic graded pieces of the abutment and its weight-zero
subspace, conditional on such convergence data in mixed Hodge structures.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.Weights

variable {C : Type*} [Category* C] [Abelian C]

/-- The position of row q on the nth diagonal. We only use q ≤ n. -/
abbrev diagonal (n q : ℕ) := (n - q, q)

/-- Page n + 2 is stable along the entire nth diagonal by first-quadrant support. -/
abbrev stableTerm (E : CohomologicalSpectralSequenceNat C 1) (n q : ℕ) :=
  (E.page (n + 2)).X (diagonal n q)

theorem d_from_diagonal (E : CohomologicalSpectralSequenceNat C 1)
    {n q : ℕ} (hq : q ≤ n) (r : ℤ) (hr : (n : ℤ) + 2 ≤ r) (j : ℕ × ℕ) :
    (E.page r).d (diagonal n q) j = 0 := by
  apply HomologicalComplex.shape
  intro h
  have hq' : (q : ℤ) + (1 - r) = j.2 := h.2
  omega

theorem d_to_diagonal (E : CohomologicalSpectralSequenceNat C 1)
    (n q : ℕ) (r : ℤ) (hr : (n : ℤ) + 2 ≤ r) (j : ℕ × ℕ) :
    (E.page r).d j (diagonal n q) = 0 := by
  apply HomologicalComplex.shape
  intro h
  have hp : (j.1 : ℤ) + r = ((n - q : ℕ) : ℤ) := h.1
  omega

/-- Consecutive pages on this diagonal agree from n + 2 on, irrespective of purity. -/
def diagonalStepIso (E : CohomologicalSpectralSequenceNat C 1)
    {n q : ℕ} (hq : q ≤ n) (r : ℤ) (hr : (n : ℤ) + 2 ≤ r) :
    (E.page r).X (diagonal n q) ≅ (E.page (r + 1)).X (diagonal n q) :=
  ((E.page r).iCyclesIso _ _ rfl (d_from_diagonal E hq r hr _)).symm ≪≫
    (E.page r).isoHomologyπ _ _ rfl (d_to_diagonal E n q r hr _) ≪≫
    E.iso r (r + 1) (diagonal n q)

/-- The step from the subobject with rows below q to the one including row q. -/
abbrev filtrationStep {H : C} (A : Filtration H ℕ) (q : ℕ) : A.obj q ⟶ A.obj (q + 1) :=
  A.diagram.map (homOfLE (Nat.le_succ q))

/-- Convergence data in a fixed total degree n. The subobject at q records
rows strictly below q. The indices after n + 1 carry no additional information
since the map to H is already invertible at n + 1. -/
structure Abutment (E : CohomologicalSpectralSequenceNat C 1) (n : ℕ) (H : C) where
  /-- A filtration by subobjects of H. -/
  filtration : Filtration H ℕ
  /-- No rows have been included yet. -/
  bot : IsZero (filtration.obj 0)
  /-- All rows have been included. -/
  top : IsIso (filtration.ι.app (n + 1))
  /-- Projection to the quotient for row q. -/
  π (q : ℕ) (hq : q ≤ n) : filtration.obj (q + 1) ⟶ stableTerm E n q
  /-- Each projection kills the preceding filtration step. -/
  zero (q : ℕ) (hq : q ≤ n) : filtrationStep filtration q ≫ π q hq = 0
  /-- These are precisely the successive quotients. -/
  shortExact (q : ℕ) (hq : q ≤ n) :
    (ShortComplex.mk _ _ (zero q hq)).ShortExact

namespace Abutment

variable {E E' : CohomologicalSpectralSequenceNat C 1} {n : ℕ} {H H' : C}
  (A : Abutment E n H) (B : Abutment E' n H')

/-- The underlying filtered object in mathlib. -/
abbrev filtered : FilteredObject C ℕ := ⟨H, A.filtration⟩

@[reassoc]
theorem step_ι (q : ℕ) :
    filtrationStep A.filtration q ≫ A.filtration.ι.app (q + 1) = A.filtration.ι.app q :=
  (A.filtration.ι.naturality (homOfLE (Nat.le_succ q))).trans (Category.comp_id _)

/-- A morphism of convergent diagrams. The map on the filtered objects
is required to induce the given spectral sequence map on the quotients. -/
structure Hom where
  /-- Morphism of spectral sequences. -/
  pages : E ⟶ E'
  /-- Morphism of filtered abutments. -/
  abutment : A.filtered ⟶ B.filtered
  /-- Compatibility on the stable page. -/
  comm (q : ℕ) (hq : q ≤ n) :
    abutment.natTrans.app (q + 1) ≫ B.π q hq =
      A.π q hq ≫ (pages.hom (n + 2)).f (diagonal n q)

section ExactFunctor

variable {D : Type*} [Category* D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- If F kills all rows before q then it kills the filtration step before q. -/
theorem isZero_before {q : ℕ} (hq : q ≤ n + 1)
    (h : ∀ j, j < q → IsZero (F.obj (stableTerm E n j))) :
    IsZero (F.obj (A.filtration.obj q)) := by
  induction q with
  | zero => exact F.map_isZero A.bot
  | succ q ih =>
    exact ((A.shortExact q (by omega)).map_of_exact F).exact.isZero_of_both_isZero
      (ih (by omega) (fun j hj => h j (by omega))) (h q (by omega))

/-- If F kills every subsequent quotient, the map from the filtration
step to the whole object becomes an isomorphism. -/
theorem isIso_after {q : ℕ} (hq : q ≤ n + 1)
    (h : ∀ j, j ≤ n → q ≤ j → IsZero (F.obj (stableTerm E n j))) :
    IsIso (F.map (A.filtration.ι.app q)) := by
  induction hq using Nat.decreasingInduction with
  | self =>
    have := A.top
    infer_instance
  | of_succ q hq ih =>
    have hstep : IsIso (F.map (filtrationStep A.filtration q)) :=
      ((A.shortExact q (by omega)).map_of_exact F).isIso_f_iff.mpr (h q (by omega) le_rfl)
    have := ih (fun j hj hqj => h j hj (by omega))
    rw [← A.step_ι q, F.map_comp]
    infer_instance

variable {k : ℕ} (hk : k ≤ n)
  (h : ∀ j, j ≤ n → j ≠ k → IsZero (F.obj (stableTerm E n j)))

include h in
theorem isIso_π : IsIso (F.map (A.π k hk)) :=
  ((A.shortExact k hk).map_of_exact F).isIso_g_iff.mpr
    (A.isZero_before F (Nat.le_succ_of_le hk) (fun j hj => h j (by omega) (by omega)))

include hk h in
/-- An exact functor killing all but one quotient identifies the remaining
quotient with the whole abutment after applying the functor. -/
def extractIso : F.obj (stableTerm E n k) ≅ F.obj H :=
  have := A.isIso_π F hk h
  have := A.isIso_after F (Nat.succ_le_succ hk) (fun j hj hjk => h j hj (by omega))
  (asIso (F.map (A.π k hk))).symm ≪≫ asIso (F.map (A.filtration.ι.app (k + 1)))

@[reassoc]
theorem π_extractIso_hom :
    F.map (A.π k hk) ≫ (A.extractIso F hk h).hom = F.map (A.filtration.ι.app (k + 1)) := by
  have := A.isIso_π F hk h
  simp [extractIso]

@[reassoc]
theorem extractIso_naturality (φ : A.Hom B)
    (h' : ∀ j, j ≤ n → j ≠ k → IsZero (F.obj (stableTerm E' n j))) :
    F.map ((φ.pages.hom (n + 2)).f (diagonal n k)) ≫ (B.extractIso F hk h').hom =
      (A.extractIso F hk h).hom ≫ F.map φ.abutment.hom := by
  have := A.isIso_π F hk h
  rw [← cancel_epi (F.map (A.π k hk)), ← F.map_comp_assoc, ← φ.comm k hk,
    F.map_comp, Category.assoc, A.π_extractIso_hom_assoc, B.π_extractIso_hom,
    ← F.map_comp, ← F.map_comp]
  exact congrArg (fun x => F.map x) (φ.abutment.comm (k + 1))

end ExactFunctor

end Abutment

end StackMHS.Weights

namespace StackMHS.MHSCat

variable {X Y : MHSCat.{u}} {w : ℤ}

/-- A pure object is its own weight step. -/
def pureWeightIso (h : X.str.IsPure w) : X ≅ (weight w).obj X :=
  have := isIso_weightι_of_pure h
  (asIso ((weightι w).app X)).symm

@[reassoc]
theorem pureWeightIso_naturality (f : X ⟶ Y) (hX : X.str.IsPure w) (hY : Y.str.IsPure w) :
    f ≫ (pureWeightIso hY).hom = (pureWeightIso hX).hom ≫ (weight w).map f := by
  have := isIso_weightι_of_pure hX
  have := isIso_weightι_of_pure hY
  rw [← cancel_mono ((weightι w).app Y), Category.assoc, Category.assoc,
    (weightι w).naturality f]
  simp only [pureWeightIso, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id,
    Category.comp_id, IsIso.inv_hom_id_assoc, Functor.id_map]

@[reassoc]
theorem pureGrWeightIso_naturality (f : X ⟶ Y) (hX : X.str.IsPure w) (hY : Y.str.IsPure w) :
    f ≫ (pureGrWeightIso hY).hom = (pureGrWeightIso hX).hom ≫ (grWeight w).map f := by
  change f ≫ (pureWeightIso hY).hom ≫ (grWeightπ w).app Y =
    ((pureWeightIso hX).hom ≫ (grWeightπ w).app X) ≫ (grWeight w).map f
  rw [← Category.assoc, pureWeightIso_naturality, Category.assoc,
    (grWeightπ w).naturality f, Category.assoc]

end StackMHS.MHSCat

namespace StackMHS.Weights

open MHSCat

/-- Row q on the first page is pure of weight q. -/
abbrev PureRows (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) :=
  ∀ i, ((E.page 1).X i).str.IsPure i.2

variable {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}

theorem stableTerm_isPure (h : PureRows E) (n k : ℕ) :
    (stableTerm E n k).str.IsPure k :=
  isPure_page E (diagonal n k) (h _) (n + 2)

theorem weightZero_stableTerm_isZero (h : PureRows E) (n j : ℕ) (_hj : j ≤ n) (hj : j ≠ 0) :
    IsZero ((weight 0).obj (stableTerm E n j)) :=
  (isZero_weight_iff _ _).mpr ((stableTerm_isPure h n j).below 0 (by omega))

theorem grWeight_stableTerm_isZero (h : PureRows E) (n k j : ℕ) (_hj : j ≤ n) (hj : j ≠ k) :
    IsZero ((grWeight k).obj (stableTerm E n j)) :=
  (isPure_iff_grWeight_zero _ _).mp (stableTerm_isPure h n j) _ (by omega)

namespace Abutment

variable {n : ℕ} {H H' : MHSCat.{u}} (A : Abutment E n H) (B : Abutment E' n H')

/-- The cohomology of row zero identifies with the actual substructure W₀H. -/
def weightZeroIso (h : PureRows E) : (E.page 1).homology (n, 0) ≅ (weight 0).obj H :=
  firstQuadrant_homologyIso E h (n + 2) (n, 0) ≪≫
    pureWeightIso (stableTerm_isPure h n 0) ≪≫
    A.extractIso (weight 0) (Nat.zero_le n) (weightZero_stableTerm_isZero h n)

/-- More generally, the cohomology of row k in total degree n gives the kth
graded piece of the intrinsic weight filtration, for k ≤ n. -/
def grWeightIso (h : PureRows E) (k : ℕ) (hk : k ≤ n) :
    (E.page 1).homology (diagonal n k) ≅ (grWeight k).obj H :=
  firstQuadrant_homologyIso E h (n + 2) (diagonal n k) ≪≫
    pureGrWeightIso (stableTerm_isPure h n k) ≪≫
    A.extractIso (grWeight k) hk (grWeight_stableTerm_isZero h n k)

@[reassoc]
theorem weightZeroIso_naturality (φ : A.Hom B) (h : PureRows E) (h' : PureRows E') :
    HomologicalComplex.homologyMap (φ.pages.hom 1) (n, 0) ≫ (B.weightZeroIso h').hom =
      (A.weightZeroIso h).hom ≫ (weight 0).map φ.abutment.hom := by
  simp only [weightZeroIso, Iso.trans_hom, Category.assoc]
  rw [firstQuadrant_homologyIso_naturality_assoc φ.pages h h' (n + 2) (n, 0),
    pureWeightIso_naturality_assoc _ (stableTerm_isPure h n 0)]
  congr 1
  congr 1
  exact A.extractIso_naturality B (weight 0) (Nat.zero_le n) (weightZero_stableTerm_isZero h n)
      φ (weightZero_stableTerm_isZero h' n)

@[reassoc]
theorem grWeightIso_naturality (φ : A.Hom B) (h : PureRows E) (h' : PureRows E')
    (k : ℕ) (hk : k ≤ n) :
    HomologicalComplex.homologyMap (φ.pages.hom 1) (diagonal n k) ≫ (B.grWeightIso h' k hk).hom =
      (A.grWeightIso h k hk).hom ≫ (grWeight k).map φ.abutment.hom := by
  simp only [grWeightIso, Iso.trans_hom, Category.assoc]
  rw [firstQuadrant_homologyIso_naturality_assoc φ.pages h h' (n + 2) (diagonal n k),
    pureGrWeightIso_naturality_assoc _ (stableTerm_isPure h n k),
    A.extractIso_naturality B (grWeight k) hk (grWeight_stableTerm_isZero h n k)
      φ (grWeight_stableTerm_isZero h' n k)]

/-- Comparison on the rational cohomology of the first page. -/
def rationalWeightZeroIso (h : PureRows E) :
    ((MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)).homology (n, 0) ≅
      ModuleCat.of ℚ (H.str.W 0) :=
  mapHomologyIso MHSCat.forget (E.page 1) (n, 0) ≪≫ MHSCat.forget.mapIso (A.weightZeroIso h)

/-- The comparison as a linear equivalence with the actual weight subspace. -/
def weightZeroEquiv (h : PureRows E) :
    ((MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)).homology (n, 0) ≃ₗ[ℚ] H.str.W 0 :=
  (A.rationalWeightZeroIso h).toLinearEquiv

@[reassoc]
theorem rationalWeightZeroIso_naturality (φ : A.Hom B) (h : PureRows E) (h' : PureRows E') :
    HomologicalComplex.homologyMap
      ((MHSCat.forget.mapHomologicalComplex _).map (φ.pages.hom 1)) (n, 0) ≫
      (B.rationalWeightZeroIso h').hom =
    (A.rationalWeightZeroIso h).hom ≫ ModuleCat.ofHom ((hom φ.abutment.hom).weightMap 0) := by
  change HomologicalComplex.homologyMap
      ((MHSCat.forget.mapHomologicalComplex _).map (φ.pages.hom 1)) (n, 0) ≫
      (mapHomologyIso MHSCat.forget (E'.page 1) (n, 0)).hom ≫
      MHSCat.forget.map (B.weightZeroIso h').hom =
    ((mapHomologyIso MHSCat.forget (E.page 1) (n, 0)).hom ≫
      MHSCat.forget.map (A.weightZeroIso h).hom) ≫ MHSCat.forget.map ((weight 0).map φ.abutment.hom)
  rw [mapHomologyIso_naturality_assoc, ← MHSCat.forget.map_comp,
    A.weightZeroIso_naturality B φ h h', MHSCat.forget.map_comp, Category.assoc]

theorem weightZeroEquiv_naturality (φ : A.Hom B) (h : PureRows E) (h' : PureRows E')
    (x : ((MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)).homology (n, 0)) :
    B.weightZeroEquiv h' (HomologicalComplex.homologyMap
      ((MHSCat.forget.mapHomologicalComplex _).map (φ.pages.hom 1)) (n, 0) x) =
      (hom φ.abutment.hom).weightMap 0 (A.weightZeroEquiv h x) :=
  congrArg (fun f => f x) (A.rationalWeightZeroIso_naturality B φ h h')

include A in
theorem weight_zero_below (h : PureRows E) (i : ℤ) (hi : i < 0) : H.str.W i = ⊥ := by
  have hz := A.isZero_before (weight i) (le_refl (n + 1)) fun j _ =>
    (isZero_weight_iff _ _).mpr ((stableTerm_isPure h n j).below i (by omega))
  have := A.top
  exact (isZero_weight_iff H i).mp
    (hz.of_iso ((weight i).mapIso (asIso (A.filtration.ι.app (n + 1)))).symm)

include A in
theorem grWeight_zero_outside (h : PureRows E) (i : ℤ) (hi : i < 0 ∨ (n : ℤ) < i) :
    IsZero ((grWeight i).obj H) := by
  have hz := A.isZero_before (grWeight i) (le_refl (n + 1)) fun j hj =>
    (isPure_iff_grWeight_zero _ _).mp (stableTerm_isPure h n j) i (by omega)
  have := A.top
  exact hz.of_iso ((grWeight i).mapIso (asIso (A.filtration.ι.app (n + 1)))).symm

include A in
theorem weight_top_above (h : PureRows E) (i : ℤ) (hi : (n : ℤ) ≤ i) : H.str.W i = ⊤ := by
  obtain ⟨j, hj⟩ := H.str.topW
  rcases le_total j i with hji | hij
  · exact top_unique (hj.ge.trans (H.str.monoW hji))
  exact (weight_eq_of_grWeight_zero H hij
    (fun k _ _ => A.grWeight_zero_outside h k (by omega))).symm.trans hj

end Abutment

end StackMHS.Weights
