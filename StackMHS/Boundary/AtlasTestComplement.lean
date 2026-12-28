module

public import StackMHS.Boundary.AtlasGermTransport
public import StackMHS.Duality.GermNaturalityCech
public import StackMHS.Geometry.PD.Smooth

/-!
# The complement on a scheme mapping to a normal crossings stack

A morphism presented on an étale cover pulls the invariant open back to
a saturated open of that cover. Its image therefore gives the required
scheme open. Take the reduced closed complement. It can be singular.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids Set
open StackMHS.Descent.Groupoid StackMHS.Betti.GermSum.Naturality

namespace StackMHS.Boundary.NCAtlas

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {V Y : SchFT ℂ} (p : V ⟶ Y) (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)

omit [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] in
theorem test_invariant {x y : V.X} (e : p.hom x = p.hom y) :
    a.mapObjects.left x ∈ A.interiorOpen ↔ a.mapObjects.left y ∈ A.interiorOpen := by
  obtain ⟨r,hx,hy⟩ := Scheme.exists_preimage_of_isPullback
    (SFT.isPullback_hom (Cech.kernel_square p)) x y e
  have eq (z : A.groupoid.arrows.left) :
      A.groupoid.source.left z ∈ A.interiorOpen ↔ A.groupoid.target.left z ∈ A.interiorOpen :=
    Set.ext_iff.mp (congrArg SetLike.coe
      ((isInvariantOpen_iff_preimage_eq _ _).mp A.interior_invariant)) z
  rw [← hx, ← hy]
  change a.mapObjects.left ((Cech.G p).source.left r) ∈ A.interiorOpen ↔
    a.mapObjects.left ((Cech.G p).target.left r) ∈ A.interiorOpen
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
    ← a.map_source, ← a.map_target, Over.comp_left, Over.comp_left]
  exact eq _

variable [Etale p.hom]

def testOpen : Y.X.Opens :=
  ⟨p.hom '' (a.mapObjects.left ⁻¹' (A.interiorOpen : Set A.groupoid.objects.left)),
    p.hom.isOpenMap _ (A.interiorOpen.isOpen.preimage a.mapObjects.left.continuous)⟩

abbrev testInclusion := Y.openImm (A.testOpen p a)

theorem mem_germOpen_iff (x : (objects A.groupoid).pt b) :
    x ∈ A.germOpen ↔ x.val.support ∈ A.interiorOpen := by
  change x ∈ range ((objects A.groupoid).openImm A.interiorOpen).pt ↔ _
  rw [SFT.Hom.mem_range_analytic_pt, SFT.openImm_hom, Scheme.Opens.range_ι]
  rfl

theorem testOpen_iff (v : V.pt b) :
    p.an b v ∈ range ((A.testInclusion p a).an b) ↔
      (mapOver a.mapObjects).an b v ∈ A.germOpen := by
  rw [mem_germOpen_iff]
  change p.pt v ∈ range (A.testInclusion p a).pt ↔
    (a.mapObjects.left.pt v.val).support ∈ A.interiorOpen
  rw [SFT.Hom.mem_range_analytic_pt, testInclusion, SFT.openImm_hom, Scheme.Opens.range_ι]
  change (p.hom.pt v.val).support ∈ A.testOpen p a ↔ _
  erw [Scheme.pt.support_pt p.hom v.val, Scheme.pt.support_pt a.mapObjects.left v.val]
  constructor
  · rintro ⟨x,hx,e⟩
    exact (A.test_invariant p a e).mp hx
  · exact fun h => ⟨v.val.support,h,rfl⟩

open Scheme.IdealSheafData in
abbrev testClosed :=
  Y.closedImm (vanishingIdeal (A.testInclusion p a).hom.opensRange.compl)

omit [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] in
theorem testReduced :
    IsReduced (Y.closedSub (Scheme.IdealSheafData.vanishingIdeal
      (A.testInclusion p a).hom.opensRange.compl)).X :=
  inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal
    (A.testInclusion p a).hom.opensRange.compl).subscheme)

omit [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] in
theorem testPDPair [Smooth Y.π] [IsProper Y.π] {d : ℕ} (hd : ∀ y, Y.π.rdim y = d) :
    SFT.PDPair (A.testClosed p a) (A.testInclusion p a) d where
  toTruePair := (A.testInclusion p a).truePair_vanishingIdeal
  proper := inferInstance
  smooth := (A.testInclusion p a).smooth_π
  dim x := ((A.testInclusion p a).rdim_π x).trans (hd _)

end StackMHS.Boundary.NCAtlas
