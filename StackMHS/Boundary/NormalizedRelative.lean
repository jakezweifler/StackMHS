module

public import StackMHS.Boundary.NormalizedRelativePair
public import StackMHS.Boundary.NormalizedRelativeFaces
public import StackMHS.Hodge.ComponentEqualizerCech
public import StackMHS.Weights.BisimplicialWeight

/-!
# Relative weight zero via the normalization Čech nerve

Start with a finite unramified covering arrow in each simplicial degree
and a map u from the base of the cover to an ambient simplicial scheme.
Apply the calculation to a diagram B with cells identified with the
component coequalizers of the resolutions, compatibly with the faces.
This is an intermediate comparison. Its geometric inputs are the cell
identifications and vanishing of W₀ in positive degrees of the ambient
and the resolved rows.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS.Betti StackMHS.Betti.ComponentEqualizer
open scoped Simplicial

namespace StackMHS.Boundary.NormalizedRelative

variable (B : Branches.{0}) (p : SimplicialObject (Arrow (SchFT ℂ)))
  [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom] [∀ i : ℕ, Unramified (p _⦋i⦌).hom.hom]
  [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom]
  {X : SimplicialObject (SchFT ℂ)} (u : p ⋙ Arrow.rightFunc ⟶ X)
  (ambient : B.Cell 0 ≃ components X)
  (faces : ∀ j : ℕ, B.Cell (j + 1) ≃ components ((resolution p) _⦋j⦌))
  (h₀ : ∀ x : B.Cell 1, ambient (B.face (0 : Fin 1) x) =
    ComponentEqualizer.map (base p ≫ u) (faces 0 x))
  (hδ : ∀ (j : ℕ) (i : Fin (j + 2)) (x : B.Cell (j + 2)),
    faces j (B.face i x) = ComponentEqualizer.map ((resolution p).δ i) (faces (j + 1) x))
  (vanish : ∀ n : ℕ, 0 < n → (simplicialMHS (RingHom.id ℂ) n X).W 0 = ⊥)
  (vanishRows : ∀ j q : ℕ, 0 < q →
    (simplicialMHS (RingHom.id ℂ) q ((resolution p) _⦋j⦌)).W 0 = ⊥)

/-- The unaugmented calculation in coequalizer coordinates. -/
def absoluteEquiv (n : ℕ) :
    (cochains (resolution p)).homology n ≃ₗ[ℚ]
      (simplicialMHS (RingHom.id ℂ) n (p ⋙ Arrow.rightFunc)).W 0 :=
  (HomologicalComplex.homologyMapIso (rowIso (resolution p)) n).symm.toLinearEquiv.trans
    (Weights.BisimplicialTower.rowsWeightZeroEquiv (RingHom.id ℂ) n p vanishRows)

/-- Identification of the actual relative weight-zero subspace in all
augmented degrees, including disconnected ambient schemes and empty covers. -/
def ordinaryEquiv (n : ℕ) :
    B.ordinary.homology n ≃ₗ[ℚ] (relative (RingHom.id ℂ) u n).W 0 := by
  match n with
  | 0 => exact (augmentationKernel B (resolution p) faces u (base p) ambient h₀
      (base_injective p)).trans (zeroEquiv (RingHom.id ℂ) u).symm
  | 1 => exact (vertexQuotient B (resolution p) faces hδ u (base p) ambient h₀
      (base_injective p) (base_exact p)).trans (oneEquiv (RingHom.id ℂ) u vanish)
  | n + 2 =>
    exact (shiftIso B (resolution p) faces hδ n).toLinearEquiv.trans
      ((absoluteEquiv p vanishRows (n + 1)).trans
        (positiveEquiv (RingHom.id ℂ) u vanish (n + 1) (n + 2) (by omega) (by omega)))

end StackMHS.Boundary.NormalizedRelative
