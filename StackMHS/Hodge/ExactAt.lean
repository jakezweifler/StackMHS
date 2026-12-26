module

public import StackMHS.Hodge.Exact
public import StackMHS.Hodge.Abelian

/-!
# Exactness at an interior term of a long exact sequence

The input is a composable pair of rational mixed Hodge morphisms, exact at
the middle vector space. There are no assumptions at the ends. In particular,
this works for triples containing a connecting morphism.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace StackMHS.MHS.Hom

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {L : MHS U} {M : MHS V} {N : MHS Z} (f : Hom L M) (g : Hom M N)
  (he : Function.Exact f.toLinearMap g.toLinearMap)

include he

theorem grWeight_exact (n : ℤ) :
    Function.Exact (f.grWeightMap n) (g.grWeightMap n) :=
  Filtered.graded_exact M.monoW f.isStrictW g.isStrictW he n

theorem hodge_exact (p : ℤ) :
    Function.Exact (f.hodgeMap p) (g.hodgeMap p) :=
  Filtered.level_exact f.isStrictF g.isStrictF.preserves
    ((Module.FaithfullyFlat.lTensor_exact_iff_exact ℚ ℂ _ _).mpr he) p

omit he in
/-- The map on a simultaneous weight and Hodge step. -/
def weightHodgeMap (n p : ℤ) :
    (L.Wℂ n ⊓ L.F p : Submodule ℂ _) →ₗ[ℂ] (M.Wℂ n ⊓ M.F p : Submodule ℂ _) :=
  (f.toLinearMap.baseChange ℂ).restrict fun x hx =>
    ⟨f.mapWℂ n ⟨x, hx.1, rfl⟩, f.mapF p ⟨x, hx.2, rfl⟩⟩

/-- Simultaneous strictness lifts a preimage in the intersection itself. -/
theorem weightHodge_exact (n p : ℤ) :
    Function.Exact (f.weightHodgeMap n p) (g.weightHodgeMap n p) :=
  Filtered.level_exact
    (A := fun k => L.Wℂ k ⊓ L.F p) (B := fun k => M.Wℂ k ⊓ M.F p)
    (C := fun k => N.Wℂ k ⊓ N.F p)
    (f := f.toLinearMap.baseChange ℂ) (g := g.toLinearMap.baseChange ℂ)
    (fun k => f.strictWF k p) (fun k => by rw [g.strictWF k p]; exact inf_le_right)
    ((Module.FaithfullyFlat.lTensor_exact_iff_exact ℚ ℂ _ _).mpr he) n

end StackMHS.MHS.Hom

namespace StackMHS.MHSCat

variable {X Y Z : MHSCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (he : Function.Exact (hom f).toLinearMap (hom g).toLinearMap)

/-- The three terms of a sequence of MHS, using rational exactness for the zero relation. -/
def consecutive (he : Function.Exact (hom f).toLinearMap (hom g).toLinearMap) :
    ShortComplex MHSCat :=
  ShortComplex.mk f g ((comp_eq_zero_iff f g).mpr he.linearMap_comp_eq_zero)

theorem consecutive_exact : (consecutive f g he).Exact :=
  (exact_iff _).mpr he

end StackMHS.MHSCat
