module

public import StackMHS.Weights.SpectralObjectCell
public import StackMHS.Weights.ConvergenceCochain

/-!
# Convergence for finite towers of formal cells

Read a contravariant tower indexed by `Fin (l+1)` as stages
T₀ ⟶ T₁ ⟶ ⋯ ⟶ Tₗ, where stage p is the value at the reversed index l−p.
One gets a cohomological spectral sequence of rational mixed Hodge structures

    E₁(p,q) = H^(p+q)(cone(Tₚ ⟶ Tₚ₊₁))  ⟹  H^(p+q)(Tₗ).

The assumptions are the geometric opposition theorem `Geo.Mixed`, vanishing
of the displayed interval cohomology in negative rows and acyclicity of T₀.
The last hypothesis holds for the empty cell. A separate purity hypothesis
identifies the weight graded pieces of the abutment from E₁.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CellTower

open FiniteTower

variable {K : Type} [Field K] {l : ℕ}
  (s : K →+* ℂ) (T : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ)

/-- Increasing stages of the diagram, constant at its endpoints outside [0,l]. -/
abbrev stage (p : ℤ) := (T.obj (cut l p)).unop

/-- The last stage of the diagram. -/
abbrev last := (T.obj ⊥).unop

/-- The p-th interval, a genuine formal cell. -/
abbrev graded (p : ℤ) := Cell.cone (transition T (columnArrow l p))

/-- Negative rows vanish in the cohomology of the actual successive intervals. -/
def Supported : Prop :=
  ∀ p : ℤ, 0 ≤ p → p < l → ∀ m : ℤ, m < p →
    Subsingleton ((graded T p).HB (Sp.pt s) ℚ m)

/-- Acyclicity of stage zero, i.e. the top of the contravariant diagram. -/
def StartsAcyclic : Prop := ∀ n : ℤ, Subsingleton ((T.obj ⊤).unop.HB (Sp.pt s) ℚ n)

theorem startsAcyclic_of_empty (h : (T.obj ⊤).unop = Cell.empty _) : StartsAcyclic s T := by
  intro n
  rw [h]
  exact inferInstanceAs (Subsingleton (((Cell.empty _).coh (cochains s)).H n))

variable [Geo.Mixed]

theorem nonnegativeRows (hs : Supported s T) : NonnegativeRows (spectralObject s T) :=
  ⟨fun p hp hpl m hm => MHSCat.isZero_iff_subsingleton.mpr (hs p hp hpl m hm)⟩

variable (hs : Supported s T)

/-- Spectral sequence of the tower of formal cells, starting at E₁. -/
abbrev sequence : CohomologicalSpectralSequenceNat MHSCat.{0} 1 :=
  letI := nonnegativeRows s T hs
  FiniteTower.sequence (spectralObject s T)

/-- The first page consists of actual mixed Hodge structures on Betti cohomology
of the interval cells. -/
def firstPageIso (p q : ℕ) :
    ((sequence s T hs).page 1).X (p, q) ≅
      MHSCat.of (cellMHS (graded T p) s ((p : ℤ) + q)) :=
  letI := nonnegativeRows s T hs
  FiniteTower.firstPageIso (spectralObject s T) (p, q)

/-- The first differential is pullback to the common stage, followed by the cone
boundary for the next interval. -/
theorem firstPage_d (p q : ℕ) :
    ((sequence s T hs).page 1).d (p, q) (p + 1, q) =
      (firstPageIso s T hs p q).hom ≫
      MHSCat.ofHom ((cellDelta s (p + q) (transition T (columnArrow l (p + 1)))
          (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)).comp
        (cellPull s (p + q) (Cell.inCone (transition T (columnArrow l p))))) ≫
      (firstPageIso s T hs (p + 1) q).inv :=
  letI := nonnegativeRows s T hs
  FiniteTower.firstPage_d (spectralObject s T) p q

/-- Restriction from the full cone to the final stage. -/
abbrev totalMap (n : ℕ) :
    total (spectralObject s T) n ⟶ MHSCat.of (cellMHS (last T) s n) :=
  MHSCat.ofHom (cellPull s n (Cell.inCone (transition T (lower ⊤))))

variable (ha : StartsAcyclic s T)

include ha in
theorem isIso_totalMap (n : ℕ) : IsIso (totalMap s T n) :=
  MHSCat.isIso_of_bijective _ ((Cell.coneLES (cochains s)
    (transition T (lower ⊤))).bijective_f_iff.mpr ha n)

/-- The abutment of the tower is the cohomology of the final cell itself. -/
def abutment (n : ℕ) :
    Abutment (sequence s T hs) n (MHSCat.of (cellMHS (last T) s n)) :=
  letI := nonnegativeRows s T hs
  have := isIso_totalMap s T ha n
  (FiniteTower.abutment (spectralObject s T) n).transport (asIso (totalMap s T n))

variable (hp : ∀ p q : ℕ, p < l → (cellMHS (graded T p) s ((p : ℤ) + q)).IsPure q)

include hp in
/-- Purity of the cohomology of the successive cones gives pure rows. -/
theorem pureRows : PureRows (sequence s T hs) :=
  letI := nonnegativeRows s T hs
  FiniteTower.pureRows (spectralObject s T) hp

include hp in
/-- All differentials from d₂ on vanish under the stated purity hypothesis. -/
theorem degenerates : DegeneratesAt (sequence s T hs) 2 :=
  firstQuadrant_degeneration _ (pureRows s T hs hp)

/-- The cohomology of the bottom row computes weight zero of the final cell. -/
def weightZeroIso (n : ℕ) :
    ((sequence s T hs).page 1).homology (n, 0) ≅
      (MHSCat.weight 0).obj (MHSCat.of (cellMHS (last T) s n)) :=
  (abutment s T hs ha n).weightZeroIso (pureRows s T hs hp)

/-- In total degree n, the qth row computes the weight q graded piece of the
cohomology of the last stage. -/
def grWeightIso (n q : ℕ) (hq : q ≤ n) :
    ((sequence s T hs).page 1).homology (diagonal n q) ≅
      (MHSCat.grWeight q).obj (MHSCat.of (cellMHS (last T) s n)) :=
  (abutment s T hs ha n).grWeightIso (pureRows s T hs hp) q hq

/-- The comparison on actual rational Betti cohomology and its geometric
weight-zero subspace. -/
def weightZeroEquiv (n : ℕ) :
    ((MHSCat.forget.mapHomologicalComplex _).obj ((sequence s T hs).page 1)).homology (n, 0) ≃ₗ[ℚ]
      (last T).W s ℚ n 0 :=
  (abutment s T hs ha n).weightZeroEquiv (pureRows s T hs hp)

end StackMHS.Weights.CellTower
