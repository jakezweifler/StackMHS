module

public import StackMHS.Boundary.AtlasDuality
public import StackMHS.Hodge.CellBounds

/-!
# Hodge types of the two boundary groups

The relative group is computed by a geometric cone, so F⁰ is the
whole complexification. Consequently the boundary identification with
W₀ is of type (0,0). Dualizing and twisting gives the Tate structure
of type (d,d) on boundary homology in the top weight comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace StackMHS

namespace Betti.SimplicialPair

open Descent.SimplicialCell

/-- Relative cohomology, including singular or nonproper terms. -/
theorem hodge_zero {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (X : Pair K) :
    ((cohomology s i).obj (op X)).str.F 0 = ⊤ :=
  cellMHS_F_top (Cone.diagram.obj ((truncate K (stableLevel 0 i)).obj X)) s i 0 le_rfl

end Betti.SimplicialPair

namespace MHS

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (M : MHS V)

/-- Every rational map to W₀ of a structure with F⁰ full is Hodge from type (0,0). -/
def toWeightZero (h : M.F 0 = ⊤) (f : U →ₗ[ℚ] M.W 0) :
    Hom (tateSpace U 0) (M.isSub_W 0).sub where
  toLinearMap := f
  mapW i := by
    simp only [tateSpace]
    split
    · intro x _
      exact M.monoW (show 0 ≤ i by omega) x.property
    · rw [Submodule.map_bot]
      exact bot_le
  mapF i := by
    simp only [tateSpace]
    split
    · have hi : M.F i = ⊤ := top_unique (h.ge.trans (M.antiF (by omega)))
      change _ ≤ (M.F i).comap _
      rw [hi, Submodule.comap_top]
      exact le_top
    · rw [Submodule.map_bot]
      exact bot_le

/-- Dual restriction with the twist dictated by the pairing. -/
def fromDualZero (h : M.F 0 = ⊤) (m : ℤ) (f : Module.Dual ℚ (M.W 0) →ₗ[ℚ] U) :
    Hom ((M.isSub_W 0).sub.dual.twist m) (tateSpace U m) where
  toLinearMap := f
  mapW i := by
    rw [twist_W, dual_W]
    simp only [tateSpace]
    split
    · exact le_top
    · have hw : (M.isSub_W 0).sub.W (-1 - (i + 2 * m)) = ⊤ :=
        top_unique fun x _ => M.monoW (by omega) x.property
      rw [hw, Submodule.dualAnnihilator_top, Submodule.map_bot]
  mapF i := by
    rw [twist_F, dual_F]
    simp only [tateSpace]
    split
    · exact le_top
    · have hi : M.F (1 - (i + m)) = ⊤ := top_unique (h.ge.trans (M.antiF (by omega)))
      have hf : (M.isSub_W 0).sub.F (1 - (i + m)) = ⊤ := by
        change (M.F _).comap _ = ⊤
        rw [hi, Submodule.comap_top]
      rw [hf, annihilatorℂ_top, Submodule.map_bot]

end MHS

namespace Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (k : ℤ) (hk : -1 ≤ k)

theorem stackRelative_hodge_zero (i : ℤ) : (A.stackRelative i).str.F 0 = ⊤ :=
  Betti.SimplicialPair.hodge_zero (RingHom.id ℂ) i
    ((Presentation.Pair.nerves _).obj A.presentationPair)

omit [IsSFT A.groupoid.arrows.hom] in
/-- Give reduced homology the Tate structure of type (d,d). -/
def boundaryHomologyMHS (d : ℕ) (k : ℤ) (hk : -1 ≤ k) : MHSCat.{0} :=
  have := A.compact_chart
  have := A.finite_boundary_homology (augmentedDegree k hk)
  MHSCat.of (MHS.tateSpace (reducedHomology A.boundary.chains k hk) (-(d : ℤ)))

variable [Smooth A.groupoid.objects.hom]

/-- Reduced cohomology of the symmetric boundary complex, of type (0,0). -/
def boundaryCohomologyMHS : MHSCat.{0} :=
  have := Module.Finite.equiv (A.stackWeightZeroEquiv k hk).symm
  MHSCat.of (MHS.tateSpace (reducedCohomology A.boundary.chains k hk) 0)

def stackWeightZeroIso :
    A.boundaryCohomologyMHS k hk ≅ (MHSCat.weight 0).obj (A.stackRelative (k+1)) :=
  have := Module.Finite.equiv (A.stackWeightZeroEquiv k hk).symm
  let f : A.boundaryCohomologyMHS k hk ⟶ (MHSCat.weight 0).obj (A.stackRelative (k+1)) :=
    (A.stackRelative (k+1)).str.toWeightZero (A.stackRelative_hodge_zero (k+1))
      (A.stackWeightZeroEquiv k hk).toLinearMap
  have := MHSCat.isIso_of_bijective f (A.stackWeightZeroEquiv k hk).bijective
  asIso f

theorem stackWeightZeroIso_linear :
    (MHSCat.hom (A.stackWeightZeroIso k hk).hom).toLinearMap =
      (A.stackWeightZeroEquiv k hk).toLinearMap := rfl

def stackInjectionMHS : A.boundaryCohomologyMHS k hk ⟶ A.stackRelative (k+1) :=
  (A.stackWeightZeroIso k hk).hom ≫ (MHSCat.weightι 0).app _

theorem stackInjectionMHS_linear :
    (MHSCat.hom (A.stackInjectionMHS k hk)).toLinearMap = A.stackInjection k hk := rfl

variable {H : MHSCat.{0}} {d : ℕ}
    (p : MHS.Hom (H.str.tensor (A.stackRelative (k+1)).str) (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Lift the rational Kronecker identification to the Tate twist. -/
def dualInjection_topIso :
    (MHSCat.grWeight (2 * (d : ℤ))).obj H ≅ A.boundaryHomologyMHS d k hk :=
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  have := A.finite_boundary_homology (augmentedDegree k hk)
  let e := weightZeroDualEquiv A.boundary.chains A.stackRelative k hk (A.stackWeightZeroEquiv k hk)
  let f : (MHSCat.grWeight (2 * (d : ℤ))).obj H ⟶ A.boundaryHomologyMHS d k hk :=
    ((A.stackRelative (k+1)).str.fromDualZero (A.stackRelative_hodge_zero (k+1))
      (-(d : ℤ)) e.toLinearMap).comp (MHS.topWeightToDualZero p)
  have := MHSCat.isIso_of_bijective f (A.dualInjection_top k hk p hp).bijective
  asIso f

theorem dualInjection_topIso_linear :
    (MHSCat.hom (A.dualInjection_topIso k hk p hp).hom).toLinearMap =
      (A.dualInjection_top k hk p hp).toLinearMap := rfl

end Boundary.NCAtlas

end StackMHS
