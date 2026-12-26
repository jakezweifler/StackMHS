import StackMHS.Boundary.Chains
import StackMHS.Boundary.Reduction

/-! Stabilizers, augmentation, and reduced homology tests for signed chains. -/

open CategoryTheory StackMHS StackMHS.Boundary StackMHS.Boundary.Branches

#check @Branches.face_relabel
#check @Branches.generator_eq_zero_of_odd
#check @Branches.boundary_sq
#check @Branches.coboundary_apply
#check @Branches.dualIso
#check @Branches.Hom.dualIso_naturality
#check @Branches.emptyHomologyEquiv
#print axioms Branches.face_face
#print axioms Branches.face_relabel
#print axioms Branches.faceSign_exchange
#print axioms Branches.generator_eq_zero_of_odd
#print axioms Branches.dualChainsEquiv
#print axioms Branches.alternating_eq_zero_of_odd
#print axioms Branches.boundaryCell_relabel
#print axioms Branches.boundary_sq
#print axioms Branches.coboundary_apply
#print axioms Branches.coboundary_sq
#print axioms Branches.dualIso
#print axioms Branches.Hom.dualIso_naturality
#print axioms Branches.emptyHomologyEquiv
#print axioms Branches.homology_zero_of_vertex

noncomputable section

namespace StabilizerTest

/-- Quotient of a single edge by reflection. Every ordering of a given
nonempty face size represents the same ordered cell. -/
def reflectedEdge : Branches where
  Cell n := PLift (n ≤ 2)
  pull f x := ⟨(by simpa using Fintype.card_le_of_embedding f : _ ≤ _).trans x.down⟩
  pull_refl _ := rfl
  pull_trans _ _ _ := rfl

def edge : reflectedEdge.Cell 2 := ⟨le_rfl⟩

theorem edge_zero : reflectedEdge.generator edge = 0 :=
  reflectedEdge.generator_eq_zero_of_odd (permSign_swap (show (0 : Fin 2) ≠ 1 by decide)) rfl

example (a : reflectedEdge.alternating 2) : a.val edge = 0 :=
  reflectedEdge.alternating_eq_zero_of_odd (permSign_swap (show (0 : Fin 2) ≠ 1 by decide)) rfl a

example : reflectedEdge.boundary 1 (reflectedEdge.generator edge) = 0 := by
  rw [edge_zero, map_zero]

end StabilizerTest

namespace EmptyBoundary

abbrev B := ofComplex (⊥ : AbstractSimplicialComplex Empty)

local instance : IsEmpty (B.Cell 1) := ⟨fun x => nomatch x.val 0⟩

/-- The augmentation survives for the empty boundary. -/
example : reducedHomology B.chains (-1) (by decide) ≃ₗ[ℚ] ℚ := B.emptyHomologyEquiv

end EmptyBoundary

namespace DiscretePair

abbrev K : AbstractSimplicialComplex Bool := ⊥
abbrev B := ofComplex K

local instance : Nonempty (B.Cell 1) := ⟨vertex K true⟩
local instance : IsEmpty (B.Cell 2) := discrete_isEmpty (by decide)

example (x : B.chains.homology 0) : x = 0 := B.homology_zero_of_vertex x

def difference : B.Chains 1 :=
  B.generator (vertex K true) - B.generator (vertex K false)

def firstValue : B.Chains 1 →ₗ[ℚ] ℚ :=
  B.lift (fun x => if x.val 0 then 1 else 0) (by
    intro σ x
    rw [perm_eq_one_of_le_one σ (by decide), relabel_one, permSign_one, one_smul])

theorem value_difference : firstValue difference = 1 := by
  rw [difference, map_sub, firstValue, lift_generator, lift_generator]
  change (1 : ℚ) - 0 = 1
  exact sub_zero _

/-- Use the actual signed chain complex, its augmentation and absence of edges. -/
theorem reducedH0_nonzero :
    ∃ x : reducedHomology B.chains 0 (by decide), x ≠ 0 := by
  have h : B.chains.d 1 ((ComplexShape.down ℕ).next 1) difference = 0 := by
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      chains_d]
    change B.boundary 0 difference = 0
    rw [difference, map_sub, boundary_vertex, boundary_vertex, face_vertex, face_vertex,
      sub_self]
  obtain ⟨z, hz⟩ := exists_cycle B.chains 1 difference h
  refine ⟨B.chains.homologyπ 1 z, fun he => ?_⟩
  have hm := (homologyπ_eq_zero_iff B.chains 1 z).mp he
  rw [hz, (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
    chains_d] at hm
  obtain ⟨w, hw⟩ := hm
  have hd : B.boundary 1 w = difference := hw
  rw [B.chains_eq_zero (n := 2) w, map_zero] at hd
  have e := value_difference
  rw [← hd, map_zero] at e
  exact zero_ne_one e

#print axioms reducedH0_nonzero

end DiscretePair
end
