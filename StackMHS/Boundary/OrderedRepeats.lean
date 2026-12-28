module

public import StackMHS.Boundary.OrderedBaseChange
public import StackMHS.Boundary.OrderedRepeatsLocus
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Components of full and distinct branch spaces

The distinct locus of a separated unramified morphism is clopen and
commutes with Cartesian changes of chart. Its components are therefore
a subset of the full components, preserved and reflected by chart
change. On each remaining component some transposition fixes a
representative, so its alternating classes vanish over the rationals.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace StackMHS.Boundary.Ordered

section Inclusion

variable {B X : Scheme.{u}} (ν : B ⟶ X) [IsSeparated ν]

/-- Components of the distinct locus viewed as components of the full fibre power. -/
abbrev includeComponents (n : ℕ) :
    ConnectedComponents (distinctOpen ν n).toScheme → ConnectedComponents (fibrePower ν n) :=
  (distinctOpen ν n).ι.continuous.connectedComponentsMap

@[simp] theorem includeComponents_select {m n : ℕ} (ι : Fin m ↪ Fin n)
    (c : ConnectedComponents (distinctOpen ν n).toScheme) :
    includeComponents ν m ((select ν ι).continuous.connectedComponentsMap c) =
      (powerMap ν ι).continuous.connectedComponentsMap (includeComponents ν n c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg (fun f => ConnectedComponents.mk (f x)) (select_ι ν ι)

variable [Unramified ν]

/-- The distinct locus is a union of entire components of the full power. -/
theorem mk_mem_range_includeComponents (n : ℕ) (x : fibrePower ν n) :
    ConnectedComponents.mk x ∈ Set.range (includeComponents ν n) ↔
      x ∈ fibrePowerDistinctLocus ν n := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk y.val = ConnectedComponents.mk x at h
    exact (isClopen_fibrePowerDistinctLocus ν n).connectedComponent_subset
      y.property (ConnectedComponents.coe_eq_coe'.mp h.symm)
  · intro h
    exact ⟨ConnectedComponents.mk (⟨x, h⟩ : (distinctOpen ν n).toScheme), rfl⟩

theorem includeComponents_injective (n : ℕ) :
    Function.Injective (includeComponents ν n) := by
  intro a b h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  change ConnectedComponents.mk x.val = ConnectedComponents.mk y.val at h
  have hm := ConnectedComponents.coe_eq_coe'.mp h
  have hc := isClopen_fibrePowerDistinctLocus ν n
  erw [← hc.connectedComponentIn_eq y.property, connectedComponentIn_eq_image y.property] at hm
  obtain ⟨z, hz, e⟩ := hm
  exact ConnectedComponents.coe_eq_coe'.mpr (Subtype.ext e ▸ hz)

/-- The inverse-permutation action has a transposition in the stabilizer
of each component outside the distinct locus. -/
theorem exists_swap_of_not_distinct (n : ℕ) (c : ConnectedComponents (fibrePower ν n))
    (hc : c ∉ Set.range (includeComponents ν n)) :
    ∃ i j : Fin n, i ≠ j ∧
      (powerMap ν (Equiv.swap i j).symm.toEmbedding).continuous.connectedComponentsMap c = c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [mk_mem_range_includeComponents] at hc
  unfold fibrePowerDistinctLocus at hc
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hc
  obtain ⟨i, j, hij, hx⟩ := hc
  let y : (repeatOpen ν i j).toScheme := ⟨x, hx⟩
  refine ⟨i, j, hij, ?_⟩
  exact congrArg (fun f : (repeatOpen ν i j).toScheme ⟶ fibrePower ν n =>
    ConnectedComponents.mk (f y)) (repeatOpen_swap ν i j)

end Inclusion

variable {B X B' X' : Scheme.{u}} {ν : B ⟶ X} {μ : B' ⟶ X'}
    {b : B ⟶ B'} {a : X ⟶ X'} (h : IsPullback ν b a μ)
    [IsSeparated ν] [IsSeparated μ]

@[simp] theorem includeComponents_transport (n : ℕ)
    (c : ConnectedComponents (distinctOpen ν n).toScheme) :
    includeComponents μ n ((transport h n).continuous.connectedComponentsMap c) =
      (fibrePowerBaseChangeMap h n).continuous.connectedComponentsMap
        (includeComponents ν n c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg (fun f => ConnectedComponents.mk (f x)) (transport_ι h n)

/-- Full components over a distinct component are exactly the distinct
components upstairs, with no surjectivity hypothesis on the change of chart. -/
theorem mem_range_baseChange [Unramified ν] [Unramified μ] (n : ℕ)
    (c : ConnectedComponents (fibrePower ν n)) :
    (fibrePowerBaseChangeMap h n).continuous.connectedComponentsMap c ∈
      Set.range (includeComponents μ n) ↔ c ∈ Set.range (includeComponents ν n) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [Continuous.connectedComponentsMap_mk, mk_mem_range_includeComponents,
    mk_mem_range_includeComponents, fibrePowerDistinctLocus_eq_preimage h n]
  rfl

end StackMHS.Boundary.Ordered
