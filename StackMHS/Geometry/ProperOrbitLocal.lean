module

public import StackMHS.Betti.An.Proper
public import StackMHS.Betti.An.Separated
public import StackMHS.Betti.An.SFT
public import StackMHS.Geometry.Proj.Projective
public import StackMHS.Geometry.ProjectiveModel

/-!
# Local compactness of analytic points

Use projective compactifications on affine opens of the scheme.
This applies to singular schemes and to arbitrary complex fibers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace StackMHS.Descent.Groupoid

variable {K : Type} [Field K]

/-- Complex points of a separated finite-type scheme are locally compact. -/
theorem locallyCompactSpace_pt (X : SchFT K) (s : (Sp K).pt ℂ) :
    LocallyCompactSpace (X.pt s) := by
  have : WeaklyLocallyCompactSpace (X.pt s) := by
    constructor
    intro x
    obtain ⟨i, y, hy⟩ := X.X.affineCover.exists_pt x.val
    let W := X.X.affineCover.X i
    let f := X.X.affineCover.f i
    have : IsAffine W := inferInstanceAs (IsAffine (X.X.affineCover.X i))
    have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (X.X.affineCover.f i))
    have : IsSFT (f ≫ X.π) := {}
    let U : SchFT K := ⟨W, f ≫ X.π⟩
    let j : U ⟶ X := ⟨f, rfl⟩
    let z : U.pt s := ⟨y, by
      change (f ≫ X.π).pt y = _
      rw [Scheme.pt.pt_comp, show f.pt y = x.val from hy, x.property]⟩
    have : IsQuasiProjective U.π :=
      IsQuasiProjective.of_affine (f ≫ X.π)
    obtain ⟨P⟩ := Compactification.exists_of_quasiProjective U
    have : CompactSpace (P.ambient.pt s) :=
      inferInstanceAs (CompactSpace (P.ambient.π.An s))
    have : LocallyCompactSpace (U.pt s) := (P.j.isOpenEmbedding_pt s).locallyCompactSpace
    obtain ⟨L, hc, hL⟩ := exists_compact_mem_nhds z
    have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion f)
    refine ⟨j.pt '' L, hc.image (j.continuous_pt s), ?_⟩
    rw [← show j.pt z = x from Subtype.ext hy]
    exact (j.isOpenEmbedding_pt s).isOpenMap.image_mem_nhds hL
  infer_instance

end StackMHS.Descent.Groupoid
