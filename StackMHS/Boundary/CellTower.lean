module

public import StackMHS.Boundary.GeometricRow
public import StackMHS.Hodge.CellShift
public import StackMHS.Weights.ConvergenceCell
public import StackMHS.Betti.Singular.Units

/-!
# A finite tower of formal cells with ordered-branch realizations

For each actual interval of a finite tower take a map of formal cells from
the corresponding shifted scheme of ordered branches. Injectivity after
Betti realization suffices to derive first-quadrant support and purity
for smooth projective levels. Only degree zero will need a description of
the image. At and beyond the cutoff the tower is constant. Emptiness of
the scheme at the cutoff implies vanishing of all later bottom terms.

The geometric inputs concern actual maps of cells and rational Betti
cohomology. They impose no assumptions on spectral sequence pages.
The maps from ordered branch schemes into successive cones must still
be constructed in geometric applications.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Boundary.BranchTower

open Weights Weights.FiniteTower StackMHS.Betti

variable {K : Type} [Field K] {l : ℕ} (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  (T : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ)
  (ι : ∀ p : ℕ, p < l → ((Cell.single (X.level p)).shift p ⟶ CellTower.graded T p))

/-- Pullback to an ordered branch scheme, removing the column shift. -/
def intervalPullback (p : ℕ) (hp : p < l) (q : ℤ) :
    (CellTower.graded T p).HB (Sp.pt s) ℚ (p + q) →ₗ[ℚ]
      (Cell.single (X.level p)).HB (Sp.pt s) ℚ q :=
  ((Cell.single (X.level p)).shiftB (Sp.pt s) ℚ rfl).toLinearMap.comp
    (Cell.pullB (Sp.pt s) ℚ _ (ι p hp))

variable (hinj : ∀ (p : ℕ) (hp : p < l) (q : ℤ),
  Function.Injective (intervalPullback X s T ι p hp q))

include hinj in
/-- Negative rows vanish by injectivity into ordinary singular cohomology. -/
theorem supported : CellTower.Supported s T := by
  intro p hp hpl m hm
  lift p to ℕ using hp
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, m = p + q := ⟨m - p, by omega⟩
  have h := Betti.cohom_subsingleton_neg (X := (X.level p).pt (Sp.pt s))
    (A := ℚ) (i := q) (by omega)
  constructor
  intro a b
  apply hinj p (by omega) q
  apply (Cell.singleB (Sp.pt s) ℚ q (X.level p)).injective
  exact Subsingleton.elim _ _

/-- Emptiness at the truncation level implies emptiness of all higher
spaces of ordered branches, by retaining the first l labels. -/
theorem empty_of_ge (empty : IsEmpty ((X.level l).pt (Sp.pt s))) (p : ℕ) (hp : l ≤ p) :
    IsEmpty ((X.level p).pt (Sp.pt s)) :=
  ⟨fun x => empty.false ((X.pull (Fin.castLEEmb hp)).an (Sp.pt s) x)⟩

variable [Geo.Mixed]

/-- The interval pullback is automatically a morphism of mixed Hodge
structures by geometric functoriality and the shift comparison. -/
def intervalHom (p : ℕ) (hp : p < l) (q : ℤ) :
    MHS.Hom (cellMHS (CellTower.graded T p) s (p + q)) ((X.geometricRow s q).obj p).str :=
  (cellShift s (Cell.single (X.level p)) rfl).comp (cellPull s (p + q) (ι p hp))

@[simp] theorem intervalHom_toLinearMap (p : ℕ) (hp : p < l) (q : ℤ) :
    (intervalHom X s T ι p hp q).toLinearMap = intervalPullback X s T ι p hp q := rfl

/-- The spectral sequence of the actual tower, with support proved above. -/
abbrev sequence := CellTower.sequence s T (supported X s T ι hinj)

section Purity

variable (smooth : ∀ p : ℕ, p < l → Smooth (X.level p).π)
  (proj : ∀ p : ℕ, p < l → IsProjective (X.level p).π)

include hinj smooth proj

/-- Purity of every actual column needs only an injection in that degree. -/
theorem interval_pure (p : ℕ) (hp : p < l) (q : ℤ) :
    (cellMHS (CellTower.graded T p) s (p + q)).IsPure q := by
  let := smooth p hp
  let := proj p hp
  exact (smoothProjective_pure s q (X.level p)).of_injective
    (intervalHom X s T ι p hp q) (hinj p hp q)

theorem pureRows : PureRows (sequence X s T ι hinj) :=
  CellTower.pureRows s T _ (fun p q hp => interval_pure X s T ι hinj smooth proj p hp q)

theorem degenerates : DegeneratesAt (sequence X s T ι hinj) 2 :=
  firstQuadrant_degeneration _ (pureRows X s T ι hinj smooth proj)

end Purity

/-- The actual cell tower abuts to the Betti cohomology of the final stage.
The initial stage is assumed to be the empty formal cell. -/
def abutment (start : (T.obj ⊤).unop = Cell.empty _) (n : ℕ) :
    Abutment (sequence X s T ι hinj) n (MHSCat.of (cellMHS (CellTower.last T) s n)) :=
  CellTower.abutment s T _ (CellTower.startsAcyclic_of_empty s T start) n

/-- The signed bottom terms beyond the cutoff vanish by evaluation on
complex points. -/
theorem bottom_isZero (empty : IsEmpty ((X.level l).pt (Sp.pt s))) (p : ℕ) (hp : l ≤ p) :
    IsZero ((X.geometricRow s 0).term p) := by
  apply MHSCat.isZero_iff_subsingleton.mpr
  constructor
  intro a b
  apply Subtype.ext
  apply (Cell.singleB (Sp.pt s) ℚ 0 (X.level p)).injective
  apply Betti.value_ext
  intro x
  exact (empty_of_ge X s empty p hp).false x |>.elim

/-- Outside the tower, both successive stages coincide. -/
theorem interval_isZero (p : ℕ) (hp : l ≤ p) (q : ℤ) :
    IsZero (MHSCat.of (cellMHS (CellTower.graded T p) s (p + q))) :=
  isZero_column_of_ge (CellTower.spectralObject s T) (p := p) (by omega) _

variable (hrange : ∀ (p : ℕ) (hp : p < l),
  LinearMap.range (intervalPullback X s T ι p hp 0) = (X.h0Row (Sp.pt s)).alternating p)

/-- In the bottom row, the image description factors the geometric
interval maps through the sign subobjects. -/
def bottomMap (p : ℕ) (hp : p < l) :
    MHS.Hom (cellMHS (CellTower.graded T p) s (p + (0 : ℤ)))
      ((X.geometricRow s 0).term p).str :=
  (intervalHom X s T ι p hp 0).liftSub ((X.geometricRow s 0).isSub p) (hrange p hp).le

theorem bottomMap_apply (p : ℕ) (hp : p < l)
    (a : (CellTower.graded T p).HB (Sp.pt s) ℚ (p + (0 : ℤ))) :
    (bottomMap X s T ι hrange p hp a).val = intervalPullback X s T ι p hp 0 a := rfl

include hinj in
theorem bottomMap_bijective (p : ℕ) (hp : p < l) :
    Function.Bijective (bottomMap X s T ι hrange p hp).toLinearMap := by
  constructor
  · intro x y h
    exact hinj p hp 0 (congrArg Subtype.val h)
  · intro y
    have h : y.val ∈ LinearMap.range (intervalPullback X s T ι p hp 0) := by
      rw [hrange p hp]
      exact y.property
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩

/-- The required isomorphism in column p below the cutoff, built from
ordinary Betti pullback to the scheme and its image calculation. -/
def bottomIso (p : ℕ) (hp : p < l) :
    MHSCat.of (cellMHS (CellTower.graded T p) s (p + (0 : ℤ))) ≅
      (X.geometricRow s 0).term p :=
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (bottomMap X s T ι hrange p hp))
    (bottomMap_bijective X s T ι hinj hrange p hp)
  asIso (MHSCat.ofHom (bottomMap X s T ι hrange p hp))

variable (empty : IsEmpty ((X.level l).pt (Sp.pt s)))

/-- Extend the bottom row to all columns by the canonical zero-object
identifications after the cutoff. -/
def extendedIso (p : ℕ) :
    MHSCat.of (cellMHS (CellTower.graded T p) s (p + (0 : ℤ))) ≅
      (X.geometricRow s 0).term p :=
  if hp : p < l then bottomIso X s T ι hinj hrange p hp
  else (interval_isZero s T p (le_of_not_gt hp) 0).iso (bottom_isZero X s empty p (le_of_not_gt hp))

theorem extendedIso_apply (p : ℕ) (hp : p < l)
    (x : (CellTower.graded T p).HB (Sp.pt s) ℚ (p + (0 : ℤ))) :
    (MHSCat.hom (extendedIso X s T ι hinj hrange empty p).hom x).val =
      intervalPullback X s T ι p hp 0 x := by
  rw [extendedIso, dite_eq_left hp]
  rfl

/-- The first-page bottom terms are the actual alternating H⁰ spaces. -/
def firstPageIso (p : ℕ) :
    ((sequence X s T ι hinj).page 1).X (p, 0) ≅ (X.geometricRow s 0).term p :=
  CellTower.firstPageIso s T _ p 0 ≪≫ extendedIso X s T ι hinj hrange empty p

/-- The actual horizontal connecting map between adjacent intervals. -/
abbrev connecting (p : ℕ) :=
  MHSCat.ofHom ((cellDelta s (p + ((0 : ℕ) : ℤ))
      (CellTower.transition T (columnArrow l (p + 1)))
      (show (p : ℤ) + ((0 : ℕ) : ℤ) + 1 = (p + 1 : ℕ) + ((0 : ℕ) : ℤ) by omega)).comp
    (cellPull s (p + ((0 : ℕ) : ℤ)) (Cell.inCone (CellTower.transition T (columnArrow l p)))))

/-- The underlying Betti map is just the restriction followed by the cone
boundary. It is defined even without a mixed Hodge realization. -/
abbrev connectingB (p : ℕ) :=
  (Cell.δB (Sp.pt s) ℚ (CellTower.transition T (columnArrow l (p + 1)))
    (show (p : ℤ) + 0 + 1 = (p + 1 : ℕ) + (0 : ℤ) by omega)).comp
      (Cell.pullB (Sp.pt s) ℚ (p + (0 : ℤ)) (Cell.inCone (CellTower.transition T (columnArrow l p))))

theorem connecting_toLinearMap (p : ℕ) :
    (MHSCat.hom (connecting s T p)).toLinearMap = connectingB s T p := rfl

variable (comm : ∀ (p : ℕ) (hp : p + 1 < l) a,
  intervalPullback X s T ι (p + 1) hp 0 (connectingB s T p a) =
    ∑ i : Fin (p + 1), Branches.faceSign i • Cell.pullB (Sp.pt s) ℚ 0
      (Cell.singleMap (X.pull i.succAboveEmb))
      (intervalPullback X s T ι p (Nat.lt_of_succ_lt hp) 0 a))

include comm in
/-- A rational equality on each actual pair of adjacent intervals is enough.
At the cutoff and beyond both sides vanish. -/
theorem connecting_comm (p : ℕ) :
    connecting s T p ≫ (extendedIso X s T ι hinj hrange empty (p + 1)).hom =
      (extendedIso X s T ι hinj hrange empty p).hom ≫
        (X.geometricRow s 0).cochains.d p (p + 1) := by
  by_cases hp : p + 1 < l
  · rw [BranchRow.cochains_d]
    apply MHSCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change (MHSCat.hom (extendedIso X s T ι hinj hrange empty (p + 1)).hom
      (connectingB s T p a)).val =
        ((X.geometricRow s 0).differential p
          (MHSCat.hom (extendedIso X s T ι hinj hrange empty p).hom a)).val
    rw [extendedIso_apply _ _ _ _ _ _ _ _ hp, X.geometric_differential s 0,
      extendedIso_apply _ _ _ _ _ _ _ _ (Nat.lt_of_succ_lt hp)]
    exact comm p hp a
  · exact (bottom_isZero X s empty (p + 1) (le_of_not_gt hp)).eq_of_tgt _ _

include comm in
/-- The first differential in row zero is the signed sum of the pullbacks on
the actual single-cell schemes of ordered branches. -/
theorem firstPage_d (p : ℕ) :
    ((sequence X s T ι hinj).page 1).d (p, 0) (p + 1, 0) =
      (firstPageIso X s T ι hinj hrange empty p).hom ≫
        (X.geometricRow s 0).cochains.d p (p + 1) ≫
          (firstPageIso X s T ι hinj hrange empty (p + 1)).inv := by
  refine (CellTower.firstPage_d s T (supported X s T ι hinj) p 0).trans ?_
  rw [firstPageIso, firstPageIso, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    ← Category.assoc (extendedIso X s T ι hinj hrange empty p).hom,
    ← connecting_comm X s T ι hinj hrange empty comm, Category.assoc, Iso.hom_inv_id_assoc]

end StackMHS.Boundary.BranchTower
