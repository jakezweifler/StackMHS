module

public import StackMHS.Boundary.AtlasCells
public import StackMHS.Boundary.OrderedFullChains
public import StackMHS.Boundary.NormalizedRelative
public import StackMHS.Boundary.Reduction

/-!
# Weight zero of the normal crossings pair

The relative group is the cohomology of the stable cone of the actual
closed simplicial immersion. In arity zero the complex remembers the
components of the ambient stack. This is the usual reduced augmentation
for connected ambient stacks. The shift includes degree −1.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

open Betti

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- Relative Betti cohomology of this pair of simplicial schemes, with its MHS. -/
abbrev relative (i : ℤ) : MHSCat.{0} :=
  (SimplicialPair.cohomology (RingHom.id ℂ) i).obj (op A.pair)

/-- Compare the actual alternating complex with the ordinary normalization Čech row.
Repeated branches give zero, even after passing to the groupoid coequalizer. -/
def signedOrdinary (n : ℕ) :
    (dualComplex A.boundary.chains).homology n ≅ A.fullBoundary.ordinary.homology n :=
  HomologicalComplex.homologyMapIso A.boundary.dualIso n ≪≫ A.boundaryOrdinaryIso n

theorem ambientCells_face (x : A.fullBoundary.Cell 1) :
    A.ambientCells.symm (A.fullBoundary.face (0 : Fin 1) x) =
      ComponentEqualizer.map (A.toAmbient (op ⦋0⦌)) ((A.rowCells 0).symm x) := by
  apply A.ambientCells.injective
  rw [Equiv.apply_symm_apply, rowCells_augmentation, Equiv.apply_symm_apply]

theorem rowCells_symm_face (j : ℕ) (i : Fin (j+2)) (x : A.fullBoundary.Cell (j+2)) :
    (A.rowCells j).symm (A.fullBoundary.face i x) =
      ComponentEqualizer.map (A.resolution.δ i) ((A.rowCells (j+1)).symm x) := by
  apply (A.rowCells j).injective
  rw [Equiv.apply_symm_apply, rowCells_face, Equiv.apply_symm_apply]

/-- The geometric calculation assuming the positive-degree weight bounds on
the ambient and the Čech rows. See `AtlasWeightZero` for the smooth case. -/
def comparisonOfVanishing
    (ambient : ∀ n : ℕ, 0 < n → (simplicialMHS (RingHom.id ℂ) n A.ambient).W 0 = ⊥)
    (rows : ∀ j q : ℕ, 0 < q →
      (simplicialMHS (RingHom.id ℂ) q (A.resolution _⦋j⦌)).W 0 = ⊥)
    (n : ℕ) :
    (dualComplex A.boundary.chains).homology n ≃ₗ[ℚ] (A.relative n).str.W 0 :=
  (A.signedOrdinary n).toLinearEquiv.trans
    (NormalizedRelative.ordinaryEquiv A.fullBoundary A.normalization A.immersion
      A.ambientCells.symm (fun j => (A.rowCells j).symm) A.ambientCells_face
      A.rowCells_symm_face ambient rows n)

def reindex {i j : ℤ} (h : i = j) :
    (A.relative i).str.W 0 ≃ₗ[ℚ] (A.relative j).str.W 0 := by
  subst j
  exact LinearEquiv.refl _ _

end StackMHS.Boundary.NCAtlas
