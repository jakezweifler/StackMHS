module

public import StackMHS.Boundary.PairSpace
public import StackMHS.Hodge.Relative
public import StackMHS.Weights.Purity
public import StackMHS.Betti.Singular.Units

/-!
# Weight zero for an actual pair of schemes

Apply strict exactness to the long exact sequence of the pair. For smooth
quasi-projective X and D, singular cohomology in positive degrees has
positive weights. Hence W₀ of relative singular cohomology is the kernel
of restriction on H⁰ in degree zero, the cokernel in degree one and zero in
higher degrees. The resulting comparison with the augmented signed
cochains of path components is canonical, with the sign of the original
singular connecting map.

There is no need to assume a spectral sequence or a weight-zero comparison.
The morphism D → X may be arbitrary. A smooth boundary divisor in a smooth
projective compactification is the primary application.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.SmoothPair

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {D X : SchFT K} (u : D ⟶ X)

/-- The signed complex of the actual map of analytic fibers. -/
abbrev branches := (TopBranches.ofMap (u.an (Sp.pt s))).components

theorem finite_cells (n : ℕ) : Finite ((branches s u).Cell n) :=
  TopBranches.finite_cells _ n

theorem finite_chains (n : ℕ) : FiniteDimensional ℚ ((branches s u).chains.X n) := by
  let := finite_cells s u n
  exact Branches.finiteDimensional_chains (branches s u)

variable [Geo.Mixed]

/-- Every relative cohomology group has nonnegative weights. -/
theorem nonnegative (i w : ℤ) (hw : w < 0) : (relativeMHS s i u).W w = ⊥ := by
  rw [relativeMHS, MHS.transport_W, cellMHS_nonnegative _ _ _ _ hw, Submodule.map_bot]

theorem h0_top (A : SchFT K) : (singularMHS s 0 A).W 0 = ⊤ := by
  rw [singularMHS_zero]
  exact (h0_pure _).above 0 le_rfl

/-- Singular cohomology in positive degree has no weight-zero classes. -/
theorem positive (A : SchFT K) [Smooth A.π] [IsQuasiProjective A.π] (i : ℤ) (hi : 0 < i) :
    (singularMHS s i A).W 0 = ⊥ := by
  rw [singularMHS, MHS.transport_W, smoothQuasiProjective_lower s i A 0 hi, Submodule.map_bot]

section DegreeZero

/-- Nothing in degree −1 can map to relative H⁰. -/
theorem projection_injective : Function.Injective (relativeProjection s 0 u).toLinearMap := by
  apply LinearMap.ker_eq_bot.mp
  rw [(relative_exact s (-1) u (show (-1 : ℤ) + 1 = 0 by decide)).2.2.linearMap_ker_eq]
  have := cohom_subsingleton_neg (X := D.pt (Sp.pt s)) (A := ℚ) (i := -1) (by decide)
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

theorem relative_h0_pure : (relativeMHS s 0 u).IsPure 0 := by
  have h : (singularMHS s 0 X).IsPure 0 := by rw [singularMHS_zero]; exact h0_pure _
  exact h.of_injective (relativeProjection s 0 u) (projection_injective s u)

/-- Relative H⁰ maps to the kernel of ordinary restriction by projection. -/
def zeroProjection :
    (relativeMHS s 0 u).W 0 →ₗ[ℚ] LinearMap.ker (pullH ℚ (u.an (Sp.pt s)) 0) :=
  ((relativeProjection s 0 u).toLinearMap.comp ((relativeMHS s 0 u).W 0).subtype).codRestrict _
    (fun x => (relative_exact s 0 u rfl).1.apply_apply_eq_zero x.val)

theorem zeroProjection_bijective : Function.Bijective (zeroProjection s u) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext (projection_injective s u he)
  · intro x
    obtain ⟨a, ha⟩ := ((relative_exact s 0 u rfl).1 x.val).mp x.property
    exact ⟨⟨a, by rw [(relative_h0_pure s u).above 0 le_rfl]; exact Submodule.mem_top⟩,
      Subtype.ext ha⟩

/-- The kernel description of weight zero in relative degree zero. -/
def zeroEquiv :
    (relativeMHS s 0 u).W 0 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (u.an (Sp.pt s)) 0) :=
  LinearEquiv.ofBijective _ (zeroProjection_bijective s u)

@[simp] theorem zeroEquiv_apply (x : (relativeMHS s 0 u).W 0) :
    (zeroEquiv s u x).val = πH ℚ (u.an (Sp.pt s)) 0 x.val := rfl

end DegreeZero

section DegreeOne

/-- The actual connecting morphism lands in weight zero because every
degree-zero class on D has weight zero. -/
def delta : cohom ℚ (D.pt (Sp.pt s)) 0 →ₗ[ℚ] (relativeMHS s 1 u).W 0 :=
  (relativeDelta s 0 u rfl).toLinearMap.codRestrict _ (fun x =>
    (relativeDelta s 0 u rfl).mapW 0
      ⟨x, by rw [h0_top]; exact Submodule.mem_top, rfl⟩)

@[simp] theorem delta_apply (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    (delta s u a).val = δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) a := rfl

theorem delta_ker :
    LinearMap.ker (delta s u) = LinearMap.range (pullH ℚ (u.an (Sp.pt s)) 0) := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ((relative_exact s 0 u rfl).2.1 a).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (((relative_exact s 0 u rfl).2.1 a).mpr h)

variable [Smooth X.π] [IsQuasiProjective X.π]

/-- Every weight-zero class in positive relative degree comes from the
preceding weight-zero group on the boundary. -/
theorem weightDelta_surjective (i j : ℤ) (h : i + 1 = j) (hj : 0 < j) :
    Function.Surjective ((relativeDelta s i u h).weightMap 0) := by
  intro a
  apply ((relative_weight_exact s i u h 0).2.2 a).mp
  apply Subtype.ext
  have hx := ((relativeProjection s j u).weightMap 0 a).property
  exact (positive s X j hj).le hx

theorem delta_surjective : Function.Surjective (delta s u) := by
  intro a
  obtain ⟨x, hx⟩ := weightDelta_surjective s u 0 1 rfl (by decide) a
  exact ⟨x.val, hx⟩

/-- The cokernel of restriction computes W₀ in degree one. -/
def oneEquiv :
    (cohom ℚ (D.pt (Sp.pt s)) 0 ⧸ LinearMap.range (pullH ℚ (u.an (Sp.pt s)) 0)) ≃ₗ[ℚ]
      (relativeMHS s 1 u).W 0 :=
  (Submodule.quotEquivOfEq _ _ (delta_ker s u).symm).trans
    ((delta s u).quotKerEquivOfSurjective (delta_surjective s u))

@[simp] theorem oneEquiv_apply (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    oneEquiv s u ((LinearMap.range (pullH ℚ (u.an (Sp.pt s)) 0)).mkQ a) = delta s u a := by
  change oneEquiv s u (Submodule.Quotient.mk a) = _
  rw [oneEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end DegreeOne

variable [Smooth X.π] [IsQuasiProjective X.π] [Smooth D.π] [IsQuasiProjective D.π]

/-- There are no weight-zero classes in relative degrees ≥ 2. -/
theorem higher_bot (j : ℤ) (hj : 2 ≤ j) : (relativeMHS s j u).W 0 = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := weightDelta_surjective s u (j - 1) j (by omega) (by omega) ⟨x, hx⟩
  have h : a = 0 := by
    apply Subtype.ext
    exact (positive s D (j - 1) (by omega)).le a.property
  rw [h, map_zero] at ha
  exact congrArg Subtype.val ha.symm

/-- The augmented singular cochains of the branch diagram compute weight zero
of the pair in the same degree. -/
def singularEquiv (n : ℕ) :
    (TopBranches.ofMap (u.an (Sp.pt s))).singularCochains.homology n ≃ₗ[ℚ]
      (relativeMHS s n u).W 0 := by
  match n with
  | 0 => exact (TopBranches.zeroCohomology _).trans (zeroEquiv s u).symm
  | 1 => exact (TopBranches.oneCohomology _).trans (oneEquiv s u)
  | n + 2 =>
    refine LinearEquiv.ofLinearMap 0 0 ?_ ?_
    · apply LinearMap.ext
      intro x
      exact Subtype.ext (Eq.symm ((higher_bot s u (n + 2 : ℕ) (by omega)).le x.property))
    · apply LinearMap.ext
      intro x
      exact (TopBranches.higher_homology_zero (u.an (Sp.pt s)) n x).symm

/-- The class of a function on the components of D is sent to its actual
relative connecting class. -/
@[simp] theorem singularEquiv_oneπ (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    singularEquiv s u 1 (TopBranches.oneπ _ a) = delta s u a := by
  change oneEquiv s u (TopBranches.oneCohomology _ (TopBranches.oneπ _ a)) = _
  rw [TopBranches.oneCohomology_apply, oneEquiv_apply]

/-- The component comparison in each augmented degree. -/
def weightZeroEquiv (n : ℕ) :
    (dualComplex (branches s u).chains).homology n ≃ₗ[ℚ] (relativeMHS s n u).W 0 :=
  (HomologicalComplex.homologyMapIso (TopBranches.ofMap (u.an (Sp.pt s))).dualIso n).toLinearEquiv.trans
    (singularEquiv s u n)

end StackMHS.Boundary.SmoothPair
