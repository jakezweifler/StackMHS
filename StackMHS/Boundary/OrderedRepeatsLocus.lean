/-
For the diagonal lift in repeatOpen_leg compare Scheme.Hom.agreeLocus_ι_comp in
AxiomMath/Stacks, StacksFrontier/AlgebraicGeometry/FundamentalGroup/GaloisCoverSheets.lean.
Revision ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0.
Here the two maps are the projections selecting an ordered pair of branches.
-/
module

public import StackMHS.Boundary.Ordered
public import Mathlib.Logic.Equiv.Basic

/-!
# Partial diagonals of the ordered branch schemes

For an unramified map each partial diagonal is open. The two
corresponding legs agree there as scheme morphisms, including when
their values in the schemes of branches have nontrivial residue fields.
Consequently their transposition acts as the identity on this open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace StackMHS.Boundary.Ordered

variable {B X : Scheme.{u}} (ν : B ⟶ X) [Unramified ν] {n : ℕ}

/-- The open where two branches agree. -/
abbrev repeatOpen (i j : Fin n) : (fibrePower ν n).Opens :=
  fibrePowerPair ν n i j ⁻¹ᵁ (pullback.diagonal ν).opensRange

/-- On a partial diagonal the two projections agree. -/
theorem repeatOpen_leg (i j : Fin n) :
    (repeatOpen ν i j).ι ≫ fibrePowerLeg ν n i =
      (repeatOpen ν i j).ι ≫ fibrePowerLeg ν n j := by
  let p := fibrePowerPair ν n i j
  have h : Set.range ((repeatOpen ν i j).ι ≫ p) ⊆ Set.range (pullback.diagonal ν) := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  have e := IsOpenImmersion.lift_fac (pullback.diagonal ν) _ h
  have hl := congrArg (· ≫ pullback.fst ν ν) e
  have hr := congrArg (· ≫ pullback.snd ν ν) e
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    p, fibrePowerPair, pullback.lift_fst, pullback.lift_snd] at hl hr
  exact hl.symm.trans hr

/-- Interchanging the two equal branches restricts to the identity. -/
theorem repeatOpen_swap (i j : Fin n) :
    (repeatOpen ν i j).ι ≫ powerMap ν (Equiv.swap i j).symm.toEmbedding =
      (repeatOpen ν i j).ι := by
  apply powerExt ν
  · rw [Category.assoc, powerMap_proj]
  · intro k
    rw [Category.assoc, powerMap_leg]
    by_cases hki : k = i
    · subst k
      simpa using (repeatOpen_leg ν i j).symm
    by_cases hkj : k = j
    · subst k
      simpa using repeatOpen_leg ν i j
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

end StackMHS.Boundary.Ordered
