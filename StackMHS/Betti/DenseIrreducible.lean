module

public import StackMHS.Betti.DenseComponents
public import StackMHS.Betti.DenseProjective
public import StackMHS.Geometry.Proj.Projective
import StackMHS.Weights.ProjectiveResolution
import StackMHS.Betti.Point.Sub
import StackMHS.Descent.Scheme
import StackMHS.Betti.An.Set
import StackMHS.Geometry.Compactification
import StackMHS.Geometry.Ideal.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Analytic paths on irreducible complex schemes

A smooth quasi-projective scheme has a smooth projective compactification
with the same analytic path components. Resolution then gives paths for
arbitrary irreducible quasi-projective schemes over ℂ. For general
irreducible schemes we glue on affine open neighborhoods.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Set AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

/-- On a smooth quasi-projective complex scheme, points lying over
one connected component are joined by an analytic path. -/
theorem smoothQP_joined (X : SchFT ℂ) [Smooth X.π] [IsQuasiProjective X.π]
    (x y : X.pt complexBasePoint) (h : y.val.support ∈ connectedComponent x.val.support) :
    Joined x y := by
  obtain ⟨B, rfl, _⟩ := Geometry.denseCompactification X
  have he : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
    (componentMap_bijective_of_dense (RingHom.id ℂ) B.j B.j.hom.denseRange).injective
      (Quotient.sound (projective_joined B.bar.π (B.j.an _ x) (B.j.an _ y)
        (B.j.hom.continuous.mapsTo_connectedComponent _ h)))
  exact Quotient.exact he

/-- Any two complex points of an irreducible quasi-projective scheme can be
joined by a path, even for singular or nonreduced schemes. -/
theorem irreducibleQP_joined (X : SchFT ℂ) [PreirreducibleSpace X.X] [IsQuasiProjective X.π]
    (x y : X.pt complexBasePoint) : Joined x y := by
  have : Nonempty X.X := ⟨x.val.support⟩
  obtain ⟨U, g, hg, hsm, ho, hn⟩ := Geometry.exists_smooth_immersion X
  have emb : IsOpenEmbedding g := ⟨g.isEmbedding, ho⟩
  have : PreirreducibleSpace U := emb.preirreducibleSpace
  obtain ⟨M, p, hp⟩ := Resolution.resolve g X.π hsm
  have := hp.projective
  have := IsProjective.isProper p
  have : IsDominant (M.j ≫ p) := by rw [hp.comm]; exact ⟨ho.dense hn⟩
  have := IsDominant.of_comp M.j p
  have : AlgebraicGeometry.Surjective p := by infer_instance
  have := M.dense.preconnectedSpace M.j.continuous
  let Y : SchFT ℂ := ⟨M.Y, M.π⟩
  let q : Y ⟶ X := ⟨p, hp.over⟩
  have : Surjective q.hom := inferInstanceAs (Surjective p)
  have : Smooth Y.π := inferInstanceAs (Smooth M.π)
  have : IsQuasiProjective Y.π := M.quasiProjective
  obtain ⟨a, ha⟩ := Descent.SchemeDescent.an_surjective complexBasePoint q x
  obtain ⟨b, hb⟩ := Descent.SchemeDescent.an_surjective complexBasePoint q y
  change Y.pt complexBasePoint at a b
  have h : b.val.support ∈ connectedComponent a.val.support := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  have hh := (smoothQP_joined Y a b h).map (q.an _).continuous
  change q.an complexBasePoint a = x at ha
  change q.an complexBasePoint b = y at hb
  rwa [ha, hb] at hh

/-- A nonempty locally closed subset contains the support of a complex point. -/
theorem exists_pt_locallyClosed (X : SchFT ℂ) {Z : Set X.X} (hn : Z.Nonempty)
    (hl : IsLocallyClosed Z) : ∃ x : X.pt complexBasePoint, x.val.support ∈ Z := by
  have : JacobsonSpace X.X := LocallyOfFiniteType.jacobsonSpace X.π
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hn hl
  let u := pointOfClosedPoint X.π x hc
  refine ⟨⟨⟨u⟩, Scheme.pt.ext ?_⟩, ?_⟩
  · change u ≫ X.π = Sp.map (RingHom.id ℂ)
    rw [Sp.map_id]
    exact pointOfClosedPoint_comp _ _ _
  · change u (IsLocalRing.closedPoint ℂ) ∈ Z
    exact (pointOfClosedPoint_apply X.π x hc (IsLocalRing.closedPoint ℂ)).symm ▸ hx

private theorem joined_in_affine (X : SchFT ℂ) [PreirreducibleSpace X.X]
    (V : X.X.affineOpens) (x y : X.pt complexBasePoint)
    (hx : x.val.support ∈ V.val) (hy : y.val.support ∈ V.val) : Joined x y := by
  let j := X.openImm V.val
  have : PreirreducibleSpace (X.openSub V.val).X := V.val.ι.isOpenEmbedding.preirreducibleSpace
  have : IsAffine (X.openSub V.val).X := V.property
  have := SnPair.ProjectiveInputs.affine (X.openSub V.val)
  have hl (t : X.pt complexBasePoint) (ht : t.val.support ∈ V.val) :
      t ∈ Set.range (j.an complexBasePoint) := by
    apply (j.mem_range_analytic_pt t).mpr
    dsimp [j]
    rw [SFT.openImm_hom, V.val.range_ι]
    exact ht
  obtain ⟨a, rfl⟩ := hl x hx
  obtain ⟨b, rfl⟩ := hl y hy
  exact (irreducibleQP_joined _ a b).map (j.an _).continuous

/-- Complex points on any irreducible separated finite-type scheme are
joined by paths. -/
theorem irreducible_joined (X : SchFT ℂ) [PreirreducibleSpace X.X]
    (x y : X.pt complexBasePoint) : Joined x y := by
  obtain ⟨U, hU⟩ := Scheme.IdealSheafData.exists_mem_affine x.val.support
  obtain ⟨V, hV⟩ := Scheme.IdealSheafData.exists_mem_affine y.val.support
  obtain ⟨w, hw, hw'⟩ := exists_pt_locallyClosed X
    (nonempty_preirreducible_inter U.val.isOpen V.val.isOpen ⟨_, hU⟩ ⟨_, hV⟩)
    (U.val.isOpen.inter V.val.isOpen).isLocallyClosed
  exact (joined_in_affine X U x w hU hw).trans (joined_in_affine X V w y hw' hV)

open Scheme.IdealSheafData in
/-- Points supported on one closed irreducible subset are joined by a path. -/
theorem irreducible_closed_joined (X : SchFT ℂ) {Z : Set X.X}
    (hc : IsClosed Z) (hi : IsIrreducible Z) (x y : X.pt complexBasePoint)
    (hx : x.val.support ∈ Z) (hy : y.val.support ∈ Z) : Joined x y := by
  let I := vanishingIdeal (⟨Z, hc⟩ : Closeds X.X)
  have he : range I.subschemeι = Z := I.range_subschemeι.trans (coe_support_vanishingIdeal _)
  let Y : SchFT ℂ := { X := I.subscheme, π := I.subschemeι ≫ X.π, sft := {} }
  let j : Y ⟶ X := ⟨I.subschemeι, rfl⟩
  have : IsClosedImmersion j.hom := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IrreducibleSpace Y.X := I.subschemeι.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    (isIrreducible_iff_irreducibleSpace.mp (by rw [he]; exact hi))
  have hl (t : X.pt complexBasePoint) (ht : t.val.support ∈ Z) :
      t ∈ Set.range (j.an complexBasePoint) := by
    apply (j.mem_range_analytic_pt t).mpr
    exact he.symm ▸ ht
  obtain ⟨a, rfl⟩ := hl x hx
  obtain ⟨b, rfl⟩ := hl y hy
  exact (irreducible_joined _ a b).map (j.an _).continuous

end StackMHS.Betti
