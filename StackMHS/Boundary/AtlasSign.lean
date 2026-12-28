module

public import StackMHS.Betti.SimplicialClopen
public import StackMHS.Boundary.AtlasCoefficientsDistinct

/-!
# The sign subspace is supported on distinct tuples

The ordered Čech powers include every diagonal. On each clopen part with
a repeated coordinate, a transposition restricts to the identity. It acts
by minus one on every alternating cohomology class. Over ℚ this forces
the restriction to vanish, in *every* cohomological degree.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS.Descent.SimplicialBetti

namespace StackMHS.Boundary.NCAtlas
open Betti

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ) (q : ℤ) (n : ℕ)

/-- Rational restriction to the disjoint simplicial pieces is an isomorphism. -/
def pieceEquiv : HB (Sp.pt s) ℚ (A.fullLevel n) q ≃ₗ[ℚ]
    ∀ d, HB (Sp.pt s) ℚ (A.piece n d) q :=
  SimplicialClopen.cohomologyEquiv (Sp.pt s) (A.pieceIncl n)
    (A.piece_disjoint n) (A.piece_cover n) ℚ q

theorem distinct_surjective :
    Function.Surjective (pullB (Sp.pt s) ℚ q (A.distinctIncl n)) := by
  intro y
  let u : ∀ d, HB (Sp.pt s) ℚ (A.piece n d) q
    | none => y
    | some _ => 0
  obtain ⟨x, hx⟩ := (A.pieceEquiv s q n).surjective u
  exact ⟨x, congrFun hx none⟩

theorem repeated_zero (d : PairIndex n)
    (x : (A.coefficients s q).branchRow.alternating n) :
    pullB (Sp.pt s) ℚ q (A.pieceIncl n (some d)) x.val = 0 := by
  let σ := Equiv.swap d.val.1 d.val.2
  have e : pullB (Sp.pt s) ℚ q (A.fullPull σ.symm) x.val = -x.val := by
    have h := x.property σ
    rw [show Branches.permSign σ = -1 from Branches.permSign_swap d.property,
      neg_one_smul] at h
    exact h
  have h : pullB (Sp.pt s) ℚ q (A.pieceIncl n (some d)) x.val =
      pullB (Sp.pt s) ℚ q (A.pieceIncl n (some d))
        (pullB (Sp.pt s) ℚ q (A.fullPull σ.symm) x.val) := by
    have t := pullS_comp (SFT.anFunctor (Sp.pt s)) ℚ q (A.pieceIncl n (some d))
      (A.fullPull (Equiv.swap d.val.1 d.val.2).symm)
    rw [A.piece_swap] at t
    exact DFunLike.congr_fun t x.val
  erw [e, map_neg] at h
  have ht : (2 : ℚ) • pullB (Sp.pt s) ℚ q (A.pieceIncl n (some d)) x.val = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp ht).resolve_left two_ne_zero

theorem alternating_detected (x : (A.coefficients s q).branchRow.alternating n)
    (h : pullB (Sp.pt s) ℚ q (A.distinctIncl n) x.val = 0) : x.val = 0 := by
  apply (A.pieceEquiv s q n).injective
  erw [map_zero]
  funext d
  cases d with
  | none => exact h
  | some d => exact A.repeated_zero s q n d x

/-- Restricting to distinct branches induces a bijection on sign subspaces.
For surjectivity, extend by zero and apply the sign projector. -/
theorem restrict_bijective :
    Function.Bijective ((A.restrictRow s q).termMap n) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply A.alternating_detected s q n (x-y)
    have e : (A.restrictRow s q).termMap n (x-y) = 0 := by
      rw [map_sub, h, sub_self]
    exact congrArg Subtype.val e
  · intro y
    obtain ⟨x, hx⟩ := A.distinct_surjective s q n y.val
    refine ⟨⟨_, (A.coefficients s q).branchRow.projector_mem x⟩, Subtype.ext ?_⟩
    exact ((A.restrictRow s q).projector_comm (n := n) x).trans
      ((congrArg ((A.distinctRow s q).projector n) hx).trans
        ((A.distinctRow s q).projector_fixed y.property))

/-- The restriction is an isomorphism in MHS, term by term. -/
theorem restrict_isIso :
    IsIso ((A.restrictRow s q).cochainsMap.f n) :=
  (MHSCat.isIso_iff_bijective _).mpr (A.restrict_bijective s q n)

theorem restrictRow_isIso : IsIso (A.restrictRow s q).cochainsMap := by
  have := A.restrict_isIso s q
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Compare the actual signed complexes, including the ambient term. -/
def signRestrictionIso :
    (A.coefficients s q).branchRow.cochains ≅ (A.distinctRow s q).cochains :=
  have := A.restrictRow_isIso s q
  asIso (A.restrictRow s q).cochainsMap

/-- The signed row on distinct branches computes the same E₂ terms
as the ordinary augmented row of normalization Čech powers. -/
def signHomologyIso :
    (A.distinctRow s q).cochains.homology n ≅ (A.coefficients s q).ordinary.homology n :=
  HomologicalComplex.homologyMapIso (A.signRestrictionIso s q).symm n ≪≫
    (A.coefficients s q).signedIso n

end StackMHS.Boundary.NCAtlas
