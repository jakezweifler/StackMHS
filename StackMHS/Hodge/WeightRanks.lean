module

public import StackMHS.Hodge.GradedDual
public import StackMHS.Hodge.ExactFunctor

/-!
# Dimensions and isomorphisms of weight pieces

These facts apply to arbitrary finite-dimensional rational mixed Hodge structures.
-/

@[expose] public noncomputable section

open CategoryTheory Module

universe u

namespace StackMHS.MHS

theorem graded_rank {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (M : MHS V) (k : ℤ) :
    finrank ℚ (Filtered.Graded M.W k) + finrank ℚ (M.W (k - 1)) = finrank ℚ (M.W k) := by
  have e := Submodule.submoduleOfEquivOfLe
    (M.monoW (show k - 1 ≤ k by omega))
  exact e.finrank_eq ▸ (Filtered.previous M.W k).finrank_quotient_add_finrank

theorem weight_rank_iso {A B : MHSCat.{u}} (e : A ≅ B) (k : ℤ) :
    finrank ℚ (A.str.W k) = finrank ℚ (B.str.W k) :=
  (MHSCat.forget.mapIso ((MHSCat.weight k).mapIso e)).toLinearEquiv.finrank_eq

/-- Taking the dual and twisting reverses a comparison. -/
def dualTwist (m : ℤ) {A B : MHSCat.{u}} (e : A ≅ B) :
    MHSCat.of (B.str.dual.twist m) ≅ MHSCat.of (A.str.dual.twist m) := by
  let f := MHSCat.ofHom ((MHSCat.hom e.hom).dual.twist m)
  have h := (MHSCat.isIso_iff_bijective e.hom).mp inferInstance
  have := MHSCat.isIso_of_bijective f ⟨LinearMap.dualMap_injective_of_surjective h.surjective,
    LinearMap.dualMap_surjective_of_injective h.injective⟩
  exact asIso f

/-- If the weight filtration jumps only at k, projection to grade k is an isomorphism. -/
def projectionIso {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (M : MHS V) (k : ℤ) (lo : M.W (k - 1) = ⊥) (hi : M.W k = ⊤) :
    MHSCat.of M ≅ MHSCat.of (M.grWeight k) := by
  let p := M.projectTopWeight k hi
  have hinj : Function.Injective p.toLinearMap := by
    intro x y h
    have hp := (MHS.weightProjection_bijective_of_bot M k lo).injective
    exact congrArg Subtype.val (hp (a₁ := ⟨x, hi.ge Submodule.mem_top⟩)
      (a₂ := ⟨y, hi.ge Submodule.mem_top⟩) h)
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom p)
    ⟨hinj, M.projectTopWeight_surjective k hi⟩
  exact asIso (MHSCat.ofHom p)

end StackMHS.MHS
