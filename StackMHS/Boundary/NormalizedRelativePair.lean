module

public import StackMHS.Hodge.SimplicialPairExact

/-!
# Weight zero of a simplicial pair with smooth-type ambient cohomology

Suppose W₀ vanishes in positive degree on X. For a simplicial map u : Z ⟶ X
the relative group in degree zero is the kernel of restriction on H⁰ and
its weight-zero part in degree one is the cokernel. In higher degrees the
actual connecting morphism shifts W₀ of Z isomorphically to W₀ of the pair.
The first assertion does not use the vanishing hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS.Betti StackMHS.Descent.SimplicialBetti

namespace StackMHS.Boundary.NormalizedRelative

variable {K : Type} [Field K] (s : K →+* ℂ)
    {Z X : SimplicialObject (SchFT K)} (u : Z ⟶ X)

/-- The relative mixed Hodge structure on the stable simplicial cone. -/
abbrev relative (i : ℤ) := ((SimplicialPair.cohomology s i).obj (op (Arrow.mk u))).str

abbrev proj (i : ℤ) : MHS.Hom (relative s u i) (simplicialMHS s i X) :=
  MHSCat.hom ((SimplicialPair.projection s i).app (op (Arrow.mk u)))

abbrev delta {i j : ℤ} (h : i + 1 = j) : MHS.Hom (simplicialMHS s i Z) (relative s u j) :=
  MHSCat.hom ((SimplicialPair.connecting s i h).app (op (Arrow.mk u)))

theorem exact_projection (i : ℤ) :
    Function.Exact (proj s u i).toLinearMap (pullB (Sp.pt s) ℚ i u) :=
  (SimplicialPair.longExact s (Arrow.mk u)).mid i

theorem exact_delta {i j : ℤ} (h : i + 1 = j) :
    Function.Exact (pullB (Sp.pt s) ℚ i u) (delta s u h).toLinearMap :=
  SimplicialPair.exact_right s i (Arrow.mk u) h

theorem exact_relative {i j : ℤ} (h : i + 1 = j) :
    Function.Exact (delta s u h).toLinearMap (proj s u j).toLinearMap :=
  SimplicialPair.exact_left s i (Arrow.mk u) h

/-- Relative H⁰ embeds into absolute H⁰ since the preceding term vanishes. -/
theorem projection_injective : Function.Injective (proj s u 0).toLinearMap := by
  apply LinearMap.ker_eq_bot.mp
  rw [(exact_relative s u (show (-1 : ℤ) + 1 = 0 by decide)).linearMap_ker_eq]
  have := HS_vanish_negative (SFT.anFunctor (Sp.pt s)) ℚ Z (show (-1 : ℤ) < 0 by decide)
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

theorem relative_zero_pure : (relative s u 0).IsPure 0 := by
  have h : (simplicialMHS s 0 X).IsPure 0 := by
    rw [simplicial_zero_eq]
    exact MHS.isPure_tateSpace _ 0
  exact h.of_injective (proj s u 0) (projection_injective s u)

/-- Kernel of the actual map on H⁰. -/
def zeroEquiv :
    (relative s u 0).W 0 ≃ₗ[ℚ] LinearMap.ker (pullB (Sp.pt s) ℚ 0 u) := by
  let f := ((proj s u 0).toLinearMap.comp ((relative s u 0).W 0).subtype).codRestrict
    (LinearMap.ker (pullB (Sp.pt s) ℚ 0 u))
    (fun x => (exact_projection s u 0).apply_apply_eq_zero x.val)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (projection_injective s u (congrArg Subtype.val h))
  · intro x
    obtain ⟨a, ha⟩ := ((exact_projection s u 0) x.val).mp x.property
    exact ⟨⟨a, by rw [(relative_zero_pure s u).above 0 le_rfl]; exact Submodule.mem_top⟩,
      Subtype.ext ha⟩

@[simp] theorem zeroEquiv_apply (x : (relative s u 0).W 0) :
    (zeroEquiv s u x).val = (proj s u 0).toLinearMap x.val := rfl

/-- In degree zero the boundary map already lands in weight zero. -/
def deltaZero : HB (Sp.pt s) ℚ Z 0 →ₗ[ℚ] (relative s u 1).W 0 :=
  (delta s u (show (0 : ℤ) + 1 = 1 by rfl)).toLinearMap.codRestrict _ fun x =>
    (delta s u _).mapW 0 ⟨x, by
      rw [simplicial_zero_eq, (MHS.isPure_tateSpace _ 0).above 0 le_rfl]
      exact Submodule.mem_top, rfl⟩

theorem deltaZero_ker :
    LinearMap.ker (deltaZero s u) = LinearMap.range (pullB (Sp.pt s) ℚ 0 u) := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ((exact_delta s u rfl) a).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (((exact_delta s u rfl) a).mpr h)

variable (vanish : ∀ n : ℕ, 0 < n → (simplicialMHS s n X).W 0 = ⊥)

include vanish in
theorem delta_surjective (i j : ℕ) (h : (i : ℤ) + 1 = j) :
    Function.Surjective ((delta s u h).weightMap 0) := by
  intro a
  apply ((MHS.Hom.weight_exact (delta s u h) (proj s u j) (exact_relative s u h) 0) a).mp
  apply Subtype.ext
  exact (vanish j (by omega)).le ((proj s u j).weightMap 0 a).property

include vanish in
theorem deltaZero_surjective : Function.Surjective (deltaZero s u) := by
  intro a
  obtain ⟨x, hx⟩ := delta_surjective s u vanish 0 1 rfl a
  exact ⟨x.val, hx⟩

/-- The cokernel of H⁰(X) → H⁰(Z) gives the degree-one relative weight zero. -/
def oneEquiv :
    (HB (Sp.pt s) ℚ Z 0 ⧸ LinearMap.range (pullB (Sp.pt s) ℚ 0 u)) ≃ₗ[ℚ]
      (relative s u 1).W 0 :=
  (Submodule.quotEquivOfEq _ _ (deltaZero_ker s u).symm).trans
    ((deltaZero s u).quotKerEquivOfSurjective (deltaZero_surjective s u vanish))

@[simp] theorem oneEquiv_apply (a : HB (Sp.pt s) ℚ Z 0) :
    oneEquiv s u vanish ((LinearMap.range (pullB (Sp.pt s) ℚ 0 u)).mkQ a) = deltaZero s u a := by
  change oneEquiv s u vanish (Submodule.Quotient.mk a) = _
  rw [oneEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- For positive absolute degrees, strictness on the pair sequence gives
the shift directly, with the original sign of the connecting homomorphism. -/
def positiveEquiv (i j : ℕ) (h : (i : ℤ) + 1 = j) (hi : 0 < i) :
    (simplicialMHS s i Z).W 0 ≃ₗ[ℚ] (relative s u j).W 0 := by
  refine LinearEquiv.ofBijective ((delta s u h).weightMap 0)
    ⟨?_, delta_surjective s u vanish i j h⟩
  apply LinearMap.ker_eq_bot.mp
  rw [(MHS.Hom.weight_exact (simplicialPull s i u) (delta s u h)
    (exact_delta s u h) 0).linearMap_ker_eq]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro a
  have ha : a = 0 := Subtype.ext ((vanish i hi).le a.property)
  rw [ha, map_zero]
  rfl

end StackMHS.Boundary.NormalizedRelative
