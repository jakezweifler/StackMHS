module

public import StackMHS.Boundary.OrderedFull
public import StackMHS.Boundary.OrderedFullProperties
public import StackMHS.Boundary.Subcomplex

/-!
# Removing partial diagonals after passing to the chart coequalizer

Distinctness is preserved and reflected by both maps of the overlap,
so identifying connected components on the overlap does not identify any
additional distinct cells. Each remaining full cell is fixed by an odd
permutation. Removing these cells therefore gives an isomorphism of signed
rational chains. Applying the tuple homotopy gives the comparison with
ordinary alternating-face cohomology on full powers.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace StackMHS.Boundary.NCAtlas

open Ordered

section

open Function.Coequalizer

/-- An injection saturated for both overlap maps stays injective on the
coequalizer. The proof extends each fibre of the smaller quotient by the
empty predicate outside the injection, and descends this predicate. -/
private theorem injective_descend {α β α' β' : Type*}
    {s t : α → β} {s' t' : α' → β'} (i : α → α') (j : β → β')
    (hj : Function.Injective j)
    (hs : ∀ x, j (s x) = s' (i x)) (ht : ∀ x, j (t x) = t' (i x))
    (hs' : ∀ y, s' y ∈ Set.range j ↔ y ∈ Set.range i)
    (ht' : ∀ y, t' y ∈ Set.range j ↔ y ∈ Set.range i)
    (f : Function.Coequalizer s t → Function.Coequalizer s' t')
    (hf : ∀ x, f (Function.Coequalizer.mk s t x) = Function.Coequalizer.mk s' t' (j x)) :
    Function.Injective f := by
  intro a b h
  obtain ⟨x, rfl⟩ := mk_surjective _ _ a
  obtain ⟨y, rfl⟩ := mk_surjective _ _ b
  let P (z : β') := ∃ w, j w = z ∧ Function.Coequalizer.mk s t w = Function.Coequalizer.mk s t y
  have he (w : β) : P (j w) ↔ Function.Coequalizer.mk s t w = Function.Coequalizer.mk s t y := by
    constructor
    · rintro ⟨v, hv, hv'⟩
      exact hj hv ▸ hv'
    · exact fun hw => ⟨w, rfl, hw⟩
  have hd : P ∘ s' = P ∘ t' := by
    funext z
    apply propext
    change P (s' z) ↔ P (t' z)
    by_cases hz : z ∈ Set.range i
    · obtain ⟨w, rfl⟩ := hz
      rw [← hs, ← ht, he, he, condition]
    · constructor
      · rintro ⟨w, hw, _⟩
        exact (hz ((hs' z).mp ⟨w, hw⟩)).elim
      · rintro ⟨w, hw, _⟩
        exact (hz ((ht' z).mp ⟨w, hw⟩)).elim
  rw [hf, hf] at h
  have hp : P (j x) = P (j y) := congrArg (desc s' t' P hd) h
  exact (he x).mp (hp.symm ▸ (he y).mpr rfl)

end

variable {S : Scheme.{u}} (A : NCAtlas S)

/-- No extra identifications among distinct cells arise from the larger overlap. -/
theorem boundaryInclusion_injective (n : ℕ) :
    Function.Injective (A.boundaryInclusion.app n) :=
  injective_descend (s := A.sourceMap.app n) (t := A.targetMap.app n)
    (s' := A.fullSourceMap.app n) (t' := A.fullTargetMap.app n)
    ((includeDistinct A.overlapMap).app n) ((includeDistinct A.branchMap).app n)
    (includeComponents_injective A.branchMap n)
    (includeDistinct_chartMap A.sourceSquare n) (includeDistinct_chartMap A.targetSquare n)
    (mem_range_baseChange A.sourceSquare n) (mem_range_baseChange A.targetSquare n)
    (A.boundaryInclusion.app n) (A.boundaryInclusion_chartProjection n)

/-- A component omitted from the boundary has a repeated branch already
on any chart representative. Its stabilizer contains a transposition. -/
theorem fullBoundary_swap (n : ℕ) (x : A.fullBoundary.Cell n)
    (hx : x ∉ Set.range (A.boundaryInclusion.app n)) :
    ∃ i j : Fin n, i ≠ j ∧ A.fullBoundary.relabel (Equiv.swap i j) x = x := by
  obtain ⟨c, rfl⟩ := A.fullProjection_surjective n x
  have hc : c ∉ Set.range (includeComponents A.branchMap n) := by
    rintro ⟨y, rfl⟩
    exact hx ⟨A.chartProjection.app n y, rfl⟩
  obtain ⟨i, j, hij, h⟩ := exists_swap_of_not_distinct A.branchMap n c hc
  refine ⟨i, j, hij, ?_⟩
  rw [← Branches.Hom.app_relabel]
  exact congrArg (A.fullProjection.app n) h

theorem fullBoundary_generator_zero (n : ℕ) (x : A.fullBoundary.Cell n)
    (hx : x ∉ Set.range (A.boundaryInclusion.app n)) : A.fullBoundary.generator x = 0 := by
  obtain ⟨i, j, hij, h⟩ := A.fullBoundary_swap n x hx
  exact A.fullBoundary.generator_eq_zero_of_odd (Branches.permSign_swap hij) h

/-- Repeated branches contribute zero to the signed chain complex. -/
def boundaryChainsIso : A.boundary.chains ≅ A.fullBoundary.chains :=
  A.boundaryInclusion.chainsIso A.boundaryInclusion_injective A.fullBoundary_generator_zero

@[simp] theorem boundaryChainsIso_hom :
    A.boundaryChainsIso.hom = A.boundaryInclusion.chainsMap := rfl

/-- Restriction of alternating cochains to the distinct tuples. -/
def boundaryCochainsIso : A.fullBoundary.cochains ≅ A.boundary.cochains :=
  A.fullBoundary.dualIso.symm ≪≫ dualComplexIso A.boundaryChainsIso ≪≫ A.boundary.dualIso

@[simp] theorem boundaryCochainsIso_hom :
    A.boundaryCochainsIso.hom = A.boundaryInclusion.cochainsMap := by
  change A.fullBoundary.dualIso.inv ≫ dualComplexMap A.boundaryInclusion.chainsMap ≫
    A.boundary.dualIso.hom = _
  rw [Branches.Hom.dualIso_naturality, Iso.inv_hom_id_assoc]

/-- The bottom row with all ordered tuples computes the signed cohomology
of the actual symmetric boundary complex, including the augmentation. -/
def boundaryOrdinaryIso (n : ℕ) :
    A.boundary.cochains.homology n ≅ A.fullBoundary.ordinary.homology n :=
  HomologicalComplex.homologyMapIso A.boundaryCochainsIso.symm n ≪≫
    A.fullDiagram.signedIso n

end StackMHS.Boundary.NCAtlas
