module

import StackMHS.Boundary.OrbitComparison
import StackMHS.Geometry.Mixed

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @ClosedFamily.LabelAction.orbitComplex
#check @ClosedFamily.LabelAction.orbit_eq_iff
#check @ClosedFamily.LabelAction.orbitWeightZeroEquiv
#check @ClosedFamily.LabelAction.orbitComparison_surjective
#check @ClosedFamily.LabelAction.orbitTopWeightEquiv
#print axioms Branches.Action.orbit_eq_iff
#print axioms Branches.Action.quotient
#print axioms Branches.Action.chainsIso
#print axioms Branches.Action.projection_chainsIso
#print axioms Branches.Action.generator_zero_of_odd
#print axioms Branches.Action.orbitHomology
#print axioms Branches.Action.orbitHomology_mk
#print axioms ClosedFamily.LabelAction.action_chains
#print axioms ClosedFamily.LabelAction.orbitIso
#print axioms ClosedFamily.LabelAction.orbitIso_generator
#print axioms ClosedFamily.LabelAction.projection_orbitIso
#print axioms ClosedFamily.LabelAction.orbitWeightZeroEquiv
#print axioms ClosedFamily.LabelAction.orbitWeightZeroEquiv_apply
#print axioms ClosedFamily.LabelAction.orbitComparison_projection
#print axioms ClosedFamily.LabelAction.orbitComparison_surjective
#print axioms ClosedFamily.LabelAction.orbitComparison_ker
#print axioms ClosedFamily.LabelAction.orbitTopWeightEquiv
#print axioms ClosedFamily.LabelAction.orbitComparison_factorization

noncomputable section

namespace StackMHS.Boundary.Tests.Orbit

variable {S : Scheme.{0}} [IsLocallyNoetherian S] (X : SFT S) (s : S.pt ℂ)

/-- The closed cover by two copies of the identity on X. -/
def double : ClosedFamily X (Fin 2) where
  piece _ := X
  inc _ := 𝟙 X
  cover x := ⟨0, x, rfl⟩

/-- Exchange the copies over the identity on the base. -/
def exchange : (double X).LabelAction (𝟙 X) (Equiv.Perm (Fin 2)) where
  ambient := 1
  base := 1
  comm _ := rfl
  label := MonoidHom.id _
  piece _ _ := 𝟙 X
  over _ _ := rfl

abbrev swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
abbrev labels : Fin 2 ↪ Fin 2 := Function.Embedding.refl _

/-- Every component of the overlap gives an edge with its orientation
reversed by the nontrivial permutation. Thus no such edge survives. -/
theorem edge_zero (x : ZerothHomotopy (((double X).stratum labels).pt s)) :
    ((exchange X).orbitComplex s).generator (n := 2)
      (((exchange X).action s).orbit (n := 2) ⟨labels, x⟩) = 0 := by
  apply ((exchange X).action s).generator_zero_of_odd _ swap swap
    (Branches.permSign_swap (show (0 : Fin 2) ≠ 1 by decide))
  have h : (double X).forgetTo labels (labels ∘ swap.symm)
        (Set.range_comp_subset_range swap.symm labels) =
      ((exchange X).atElement swap).stratumMap labels := by
    apply (cancel_mono ((double X).stratumBase (labels ∘ swap.symm))).mp
    rw [ClosedFamily.forgetTo_base]
    exact (Category.comp_id ((double X).stratumBase labels)).symm.trans
      (((exchange X).atElement swap).stratumMap_base labels).symm
  exact congrArg (fun f => (⟨swap.symm.toEmbedding.trans labels,
    Weights.SimplicialTower.componentMap s f x⟩ : ((double X).strata s (𝟙 X)).Cell 2)) h

#print axioms edge_zero
#check @edge_zero

end StackMHS.Boundary.Tests.Orbit
