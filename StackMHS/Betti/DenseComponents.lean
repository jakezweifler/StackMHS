module

public import StackMHS.Betti.DenseAnalytic
public import StackMHS.Weights.ConvergenceCellSimplicialComponents
import StackMHS.Betti.An.Set

/-!
# Analytic path components under dense open immersions

For a smooth target, restriction to a dense open induces a bijection on
the path components of its complex points. This compares the actual
maps used in the simplicial weight-zero cochains.
-/

@[expose] public noncomputable section

open Topology Set AlgebraicGeometry
open StackMHS.Weights.SimplicialTower

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {U X : SchFT K}
    (j : U ⟶ X) [IsOpenImmersion j.hom] [Smooth X.π] (hd : DenseRange j.hom)

include hd in
/-- The inverse image of a path component is path connected and nonempty. -/
theorem pathComponent_preimage_of_dense (x : X.pt (Sp.pt s)) :
    IsPathConnected ((j.an (Sp.pt s)) ⁻¹' pathComponent x) := by
  have : LocallyPathConnectedSpace (X.pt (Sp.pt s)) :=
    locallyPathConnected_smooth X.π (Sp.pt s)
  rw [(j.isEmbedding_an _).isInducing.isPathConnected_iff,
    image_preimage_eq_inter_range, ← ((IsOpen.pathComponent x).inter
      (j.isOpenEmbedding_an _).isOpen_range).isConnected_iff_isPathConnected,
    j.range_an]
  exact isConnected_inter_of_basis isPathConnected_pathComponent.isConnected
    (IsOpen.pathComponent x) (fun y _ =>
      dense_open_connected_basis X.π (Sp.pt s) j.hom.isOpenEmbedding.isOpen_range hd y)

include hd in
/-- Dense open immersions of smooth schemes preserve analytic path components. -/
theorem componentMap_bijective_of_dense :
    Function.Bijective (componentMap (Sp.pt s) j) := by
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    have hj : Joined (j.an (Sp.pt s) x) (j.an (Sp.pt s) y) := Quotient.exact h
    have hp := pathComponent_preimage_of_dense s j hd (j.an (Sp.pt s) x)
    exact Quotient.sound (hp.joinedIn x (mem_pathComponent_self _) y hj).joined
  · intro a
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, hy⟩ := (pathComponent_preimage_of_dense s j hd x).nonempty
    exact ⟨.mk y, Quotient.sound (show Joined x (j.an (Sp.pt s) y) from hy).symm⟩

end StackMHS.Betti
