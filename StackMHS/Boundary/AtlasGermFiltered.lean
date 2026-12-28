module

public import StackMHS.Boundary.AtlasGermNaturality
public import StackMHS.Boundary.AtlasTestComplement
public import StackMHS.Boundary.AtlasTestDetection
public import StackMHS.Geometry.ProperSchemeTest
public import StackMHS.Geometry.OrbitGood

/-!
# Mixed Hodge compatibility of rational integration on a DM pair

Choose a smooth proper scheme test and form its actual relative pair.
Its morphism from the Čech presentation gives Hodge pullbacks that
commute with the products. On a dense family of orbits the lifts are
finite, nonempty and étale. Detection gives injectivity on top relative
cohomology, so the scheme test proves that the normalized rational
pairing is a morphism into the Tate line.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper (endpoints A.groupoid).hom]
    [CompactSpace (Orbit A.groupoid b)] {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m : ℤ} (e : i + m = 2 * (d : ℤ))

theorem germPairing_filtered :
    ∃ t : MHS.Hom ((A.ordinary i).str.tensor (A.stackRelative m).str) (MHS.tate (-(d : ℤ))),
      ∀ x y, t (x ⊗ₜ[ℚ] y) = A.germPairing hd e x y := by
  obtain ⟨Y,V,p,T,a,hY,hS,hD,hp,hs,hT,he,hI⟩ := hasSchemeTest A.groupoid hd
  let q : V ⟶ objects A.groupoid := mapOver a.mapObjects
  have : Etale (T.ι ≫ q.hom) := he
  obtain ⟨L,hL,hfin,hne,hq⟩ := exists_good_orbits A.groupoid p q T hT hI
  have P := A.testPDPair p a hD
  have := A.testReduced p a
  obtain ⟨r,u,sp,hsp,hr,comm⟩ := A.exists_germPull p a (A.testClosed p a)
    (A.testInclusion p a) P.toTruePair (A.testOpen_iff p a)
  exact A.test_pairing hd P p q (A.testOpen_iff p a) L hL hfin hne hq r u sp hsp hr comm e

/-- Cup product followed by the normalized trace, with the Tate twist. -/
def germTraceMHS :
    MHS.Hom ((A.ordinary i).str.tensor (A.stackRelative m).str) (MHS.tate (-(d : ℤ))) :=
  (A.germPairing_filtered hd e).choose

theorem germTraceMHS_apply (x : A.ordinary i) (y : A.stackRelative m) :
    A.germTraceMHS hd e (x ⊗ₜ[ℚ] y) = A.germPairing hd e x y :=
  (A.germPairing_filtered hd e).choose_spec x y

theorem germTraceMHS_linear :
    TensorProduct.curry (A.germTraceMHS hd e).toLinearMap = A.germPairing hd e :=
  LinearMap.ext fun x => LinearMap.ext fun y => A.germTraceMHS_apply hd e x y

theorem germTraceMHS_perfect :
    (TensorProduct.curry (A.germTraceMHS hd e).toLinearMap).IsPerfPair := by
  rw [germTraceMHS_linear]
  exact A.germPairing_perfect hd e

/-- Mixed Hodge version of the presentation-level rational equivalence. -/
def germPoincareIso :
    A.ordinary i ≅ MHSCat.of ((A.stackRelative m).str.dual.twist (-(d : ℤ))) where
  hom := (A.germTraceMHS hd e).curryTate
  inv := (A.germTraceMHS hd e).curryTateInv (A.germTraceMHS_perfect hd e)
  hom_inv_id := MHS.Hom.curryTateInv_comp _ _
  inv_hom_id := MHS.Hom.curryTate_comp _ _

theorem germPoincareIso_linear :
    (MHSCat.hom (A.germPoincareIso hd e).hom).toLinearMap =
      (A.germPoincare hd e).toLinearMap :=
  A.germTraceMHS_linear hd e

end StackMHS.Boundary.NCAtlas
