module

public import StackMHS.Hodge.ClassicalFirst
public import StackMHS.Boundary.PairComponents
public import StackMHS.Betti.Singular.Path

/-!
# A finite set of points in a complex scheme

The relative long exact sequence stays exact on each weight step.
The dimension formula allows singular ambient schemes. The identification
of grade one uses purity for a smooth projective ambient scheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Boundary.FinitePair

open StackMHS.Betti.First

local notation "s" => RingHom.id ℂ

/-- Every path component of a discrete space is a point. -/
theorem component_card (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    Nat.card (ZerothHomotopy T) = Nat.card T := by
  apply Nat.card_congr
  refine (Equiv.ofBijective ZerothHomotopy.mk ⟨?_, ZerothHomotopy.mk_surjective⟩).symm
  intro x y h
  obtain ⟨p⟩ : Joined x y := Quotient.exact h
  exact p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)

/-- All loops in a discrete space are constant, so its first cohomology vanishes. -/
theorem discrete_h1 (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    Subsingleton (cohom ℚ T 1) := by
  constructor
  intro a b
  apply loopValue_ext
  intro x p
  have h : p = Path.refl x := by
    apply Path.ext
    funext t
    exact (p.continuous.isConst_of_preconnectedSpace t 0).trans p.source
  rw [h, loopValue_refl, loopValue_refl]

private theorem rank_exact {A B C D : Type}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C] [FiniteDimensional ℚ C]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] D)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    finrank ℚ C = finrank ℚ D + (finrank ℚ B - finrank ℚ (LinearMap.range f)) := by
  have e := g.finrank_range_add_finrank_ker
  have t := h.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hfg] at e
  rw [LinearMap.exact_iff.mp hgh, LinearMap.range_eq_top.mpr hh, finrank_top] at t
  omega

variable {X D : SchFT ℂ} (u : D ⟶ X)

private theorem h0_rank (Y : SchFT ℂ) (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((schemeMHS s 0 Y).W k) = Nat.card (ZerothHomotopy (points Y)) := by
  have hw : (schemeMHS s 0 Y).W k = ⊤ :=
    top_unique ((scheme_weights s 0 Y).2.ge.trans ((schemeMHS s 0 Y).monoW (by omega)))
  rw [hw, finrank_top, SmoothPair.h0_finrank]

/-- The relative long exact sequence, restricted to Wₖ. For k ≥ 0 the connecting
classes of the points contribute a space of dimension max(n − 1, 0). -/
theorem finite_pair_rank [PathConnectedSpace (points X)] [Finite (points D)]
    (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((relativeMHS s 1 u).W k) =
      finrank ℚ ((schemeMHS s 1 X).W k) + (Nat.card (points D) - 1) := by
  have h₀ := schemePair_weights s 0 u (j := 1) rfl k
  have h₁ := (schemePair_weights s 1 u (j := 2) rfl k).1
  have := discrete_h1 (points D)
  have surj : Function.Surjective ((relativeProjection s 1 u).weightMap k) :=
    fun x => (h₁ x).mp (Subsingleton.elim _ _)
  rw [rank_exact _ _ _ h₀.2.1 h₀.2.2 surj, h0_rank D k hk, component_card]
  rcases isEmpty_or_nonempty (points D) with he | he
  · simp [Nat.card_of_isEmpty]
  · have inj : Function.Injective ((schemePull s 0 u).weightMap k) := by
      intro a b e
      exact Subtype.ext (SmoothPair.pullH_injective s u (congrArg Subtype.val e))
    rw [LinearMap.finrank_range_of_inj inj, h0_rank X k hk, ← SmoothPair.h0_finrank s X,
      ← (constEquiv _ ℚ ℚ).finrank_eq, finrank_self]

section

variable [Smooth X.π] [IsQuasiProjective X.π]

/-- H̃⁰ of the boundary is the cokernel of H⁰(X) → H⁰(D) for smooth quasi-projective X.
Only degree zero of the boundary is needed, even for a nonreduced D. -/
def boundaryCohomology (u : D ⟶ X) :
    reducedCohomology (SmoothPair.branches s u).chains 0 (by decide) ≃ₗ[ℚ]
      (relativeMHS s 1 u).W 0 :=
  let B := TopBranches.ofMap (u.an (Sp.pt s))
  (HomologicalComplex.homologyMapIso B.dualIso 1).toLinearEquiv.trans
    ((TopBranches.oneCohomology _).trans (SmoothPair.oneEquiv s u))

end

variable [Smooth X.π] [IsProjective X.π]

local instance : IsQuasiProjective X.π := IsProjective.isQuasiProjective _

/-- The projection H¹(X,D) → H¹(X) descends to an isomorphism on
weight one. Exactness puts every kernel class in the image of H⁰(D). -/
def relativeOneIso (u : D ⟶ X) [Finite (points D)] :
    MHSCat.of ((relativeMHS s 1 u).grWeight 1) ≅ MHSCat.of (schemeMHS s 1 X) := by
  let M := relativeMHS s 1 u
  let π := relativeProjection s 1 u
  let f := π.comp (M.isSub_W 1).inclusion
  have hker : Filtered.previous M.W 1 ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    exact ((scheme_pure s 1 X).below 0 (by decide)).le (π.mapW 0 ⟨x.val, hx, rfl⟩)
  let g := f.descQuotient (M.isSub_previous 1) hker
  have hi : Function.Injective g.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := (Filtered.previous M.W 1).mkQ_surjective x
    change π.toLinearMap y.val = 0 at hx
    obtain ⟨a, ha⟩ := ((relative_exact s 0 u rfl).2.2 y.val).mp hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change y.val ∈ M.W 0
    rw [← ha]
    exact (SmoothPair.delta s u a).property
  have := discrete_h1 (points D)
  have hs : Function.Surjective g.toLinearMap := by
    intro y
    let z : (schemeMHS s 1 X).W 1 := ⟨y, ((scheme_pure s 1 X).above 1 le_rfl).ge
      Submodule.mem_top⟩
    obtain ⟨x, hx⟩ := ((relative_weight_exact s 1 u rfl 1).1 z).mp (Subsingleton.elim _ _)
    exact ⟨(Filtered.previous M.W 1).mkQ x, congrArg Subtype.val hx⟩
  let φ : MHSCat.of (M.grWeight 1) ⟶ MHSCat.of (schemeMHS s 1 X) := MHSCat.ofHom g
  have := MHSCat.isIso_of_bijective φ ⟨hi, hs⟩
  exact asIso φ

end StackMHS.Boundary.FinitePair
