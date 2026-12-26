import StackMHS.Boundary.SingularComparison

/-! Test singular pullbacks on connected and disconnected ordered diagrams. -/

open CategoryTheory StackMHS StackMHS.Boundary OAI.NumberTheory.Transcendence.Betti

#check @TopBranches.mem_alternatingH0_iff
#check @TopBranches.differential_apply
#check @TopBranches.componentIso
#check @TopBranches.Hom.dualIso_naturality
#check @TopBranches.h0_pure
#check @TopBranches.inclusion_differentialH0
#check @TopBranches.singularRowIso
#check @TopBranches.row_generator
#check @TopBranches.pureRows_of_positive
#check @TopBranches.topWeightEquiv
#check @TopBranches.comparison_from_singular
#print axioms TopBranches.mem_alternatingH0_iff
#print axioms TopBranches.differential_apply
#print axioms TopBranches.differential_sq
#print axioms TopBranches.componentIso
#print axioms TopBranches.Hom.componentIso_naturality
#print axioms TopBranches.Hom.dualIso_naturality
#print axioms TopBranches.differential_constClass
#print axioms TopBranches.value_eq_zero_of_odd
#print axioms TopBranches.h0_pure
#print axioms TopBranches.inclusion_differentialH0
#print axioms TopBranches.singularRowIso
#print axioms TopBranches.row_generator
#print axioms TopBranches.pureRows_of_positive
#print axioms TopBranches.topWeightEquiv
#print axioms TopBranches.comparison_from_singular
#print axioms TopBranches.Hom.dualRow_comm

noncomputable section

namespace SingularRowTest

def tuples (Y : Type) [TopologicalSpace Y] : TopBranches where
  Space n := Fin n → Y
  topology _ := inferInstance
  pull f := ⟨fun x => x ∘ f, continuous_pi fun i => continuous_apply (f i)⟩
  pull_refl _ := rfl
  pull_trans _ _ _ := rfl

/-- The two orders of distinct real numbers lie in one component of ℝ².
Hence every alternating singular class vanishes at this ordered pair. -/
example (a : (tuples ℝ).alternatingH0 2) :
    value (X := (tuples ℝ).Space 2) (fun i => (i.val : ℝ)) a.val = 0 :=
  (tuples ℝ).value_eq_zero_of_odd (Branches.permSign_swap (show (0 : Fin 2) ≠ 1 by decide))
    (by
      change Joined (X := Fin 2 → ℝ) _ _
      exact PathConnectedSpace.joined _ _) a

/-- The constant class survives the augmentation map. -/
example :
    value (X := (tuples ℝ).Space 1) (fun _ => 7)
      ((tuples ℝ).differential 0 ((tuples ℝ).lowClass (by decide)
        (constClass ((tuples ℝ).Space 0) (1 : ℚ)))).val = 1 := by
  rw [TopBranches.differential_constClass]
  exact value_constClass _ _

def orderedPair : (tuples Bool).Space 2 := fun i => decide (i = 1)

/-- On two discrete points, the class taking values 0 and 1 has coboundary
+1 on the oriented edge (false, true). This tests the sign on actual singular
classes independently of the cellular quotient. -/
theorem oriented_pair :
    ∃ a : (tuples Bool).alternatingH0 1,
      value orderedPair
        ((tuples Bool).differential 1 a).val = 1 := by
  obtain ⟨b, hb⟩ := exists_value (X := (tuples Bool).Space 1)
    (fun x => if x 0 then (1 : ℚ) else 0) (by
      intro x y h
      obtain ⟨p⟩ := h
      have hxy : x = y := by
        have hd : DiscreteTopology ((tuples Bool).Space 1) :=
          inferInstanceAs (DiscreteTopology (Fin 1 → Bool))
        simpa using p.continuous.isConst_of_preconnectedSpace 0 1
      rw [hxy])
  refine ⟨(tuples Bool).lowClass le_rfl b, ?_⟩
  rw [TopBranches.differential_one, map_sub, pullH_apply, pullH_apply, value_pull, value_pull, hb, hb]
  change (1 : ℚ) - 0 = 1
  exact sub_zero _

#print axioms oriented_pair

end SingularRowTest
