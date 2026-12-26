module

public import StackMHS.Boundary.Chains

/-!
# Removing cells that vanish in signed coinvariants

For a levelwise injection of symmetric Δ-complexes, retract signed chains by
sending omitted cells to zero and inverting the inclusion elsewhere. If
all omitted cells were already zero in signed coinvariants, this gives a
chain isomorphism. In particular one can discard tuples with repeated labels
when they have odd stabilizers.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

universe u

namespace StackMHS.Boundary

/-- Contravariant transport along an isomorphism of rational complexes. -/
def dualComplexIso {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} ℚ) c} (e : K ≅ L) :
    dualComplex L ≅ dualComplex K where
  hom := dualComplexMap e.hom
  inv := dualComplexMap e.inv
  hom_inv_id := by rw [← dualComplexMap_comp, e.inv_hom_id, dualComplexMap_id]
  inv_hom_id := by rw [← dualComplexMap_comp, e.hom_inv_id, dualComplexMap_id]

namespace Branches.Hom

variable {B D : Branches.{u}} (f : Hom B D) (hf : ∀ n, Function.Injective (f.app n))
  (hz : ∀ n x, x ∉ Set.range (f.app n) → D.generator x = 0) {n : ℕ}

/-- Keep the cell in the subcomplex when possible. -/
def projectCell (x : D.Cell n) : B.Chains n := by
  classical
  exact if h : x ∈ Set.range (f.app n) then B.generator h.choose else 0

include hf in
theorem projectCell_app (x : B.Cell n) :
    f.projectCell (f.app n x) = B.generator x := by
  have h : f.app n x ∈ Set.range (f.app n) := Set.mem_range_self _
  rw [projectCell, dite_eq_left h, hf n h.choose_spec]

theorem projectCell_zero (x : D.Cell n) (hx : x ∉ Set.range (f.app n)) :
    f.projectCell x = 0 := by rw [projectCell, dite_eq_right hx]

include hf in
theorem projectCell_relabel (σ : Perm (Fin n)) (x : D.Cell n) :
    f.projectCell (D.relabel σ x) = permSign σ • f.projectCell x := by
  by_cases hx : x ∈ Set.range (f.app n)
  · obtain ⟨y, rfl⟩ := hx
    rw [← f.app_relabel, f.projectCell_app hf, f.projectCell_app hf, generator_relabel]
  · have hy : D.relabel σ x ∉ Set.range (f.app n) := by
      rintro ⟨y, hy⟩
      apply hx
      refine ⟨B.relabel σ⁻¹ y, ?_⟩
      rw [f.app_relabel, hy, ← relabel_mul, inv_mul_cancel, relabel_one]
    rw [f.projectCell_zero _ hx, f.projectCell_zero _ hy, smul_zero]

/-- Projection of signed chains, degree by degree. -/
def projectChains (n : ℕ) : D.Chains n →ₗ[ℚ] B.Chains n :=
  D.lift f.projectCell (f.projectCell_relabel hf)

theorem projectChains_left (n : ℕ) :
    (f.projectChains hf n).comp (f.onChains n) = LinearMap.id := by
  apply B.chains_ext
  intro x
  rw [LinearMap.comp_apply, onChains_generator, projectChains, lift_generator, projectCell_app _ hf]
  rfl

include hz in
theorem projectChains_right (n : ℕ) :
    (f.onChains n).comp (f.projectChains hf n) = LinearMap.id := by
  apply D.chains_ext
  intro x
  rw [LinearMap.comp_apply, projectChains, lift_generator, LinearMap.id_apply]
  by_cases hx : x ∈ Set.range (f.app n)
  · obtain ⟨y, rfl⟩ := hx
    rw [f.projectCell_app hf, onChains_generator]
  · rw [f.projectCell_zero x hx, map_zero, hz n x hx]

/-- A levelwise injection removing zero generators is an equivalence on
the signed coinvariants. -/
def onChainsEquiv (n : ℕ) : B.Chains n ≃ₗ[ℚ] D.Chains n :=
  LinearEquiv.ofLinearMap (f.onChains n) (f.projectChains hf n)
    (f.projectChains_right hf hz n) (f.projectChains_left hf n)

/-- The equivalence respects the signed boundary differential. -/
def chainsIso : B.chains ≅ D.chains :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (f.onChainsEquiv hf hz n).toModuleIso)
    (fun i j _ => f.chainsMap.comm i j)

@[simp] theorem chainsIso_hom : (f.chainsIso hf hz).hom = f.chainsMap := rfl

end Branches.Hom

end StackMHS.Boundary
