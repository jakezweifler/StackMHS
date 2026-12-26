module

public import StackMHS.Hodge.Strictness
public import StackMHS.Hodge.Graded

/-!
# Exactness of weights and Hodge levels

For morphisms of rational mixed Hodge structures the only exactness assumptions
below are on the underlying rational vector spaces. Deligne's strictness theorem
supplies the lifts at each level. See *Théorie de Hodge II*, Theorem 2.3.5.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS.Hom

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {L : MHS U} {M : MHS V} {N : MHS Z} (f : Hom L M) (g : Hom M N)

/-- The restriction of a morphism to its nth rational weight subspace. -/
def weightMap (n : ℤ) : L.W n →ₗ[ℚ] M.W n :=
  Filtered.levelMap (f := f.toLinearMap) (A := L.W) (B := M.W) f.mapW n

@[simp] theorem weightMap_apply (n : ℤ) (x : L.W n) :
    (f.weightMap n x : V) = f x := rfl

@[simp] theorem weightMap_comp (n : ℤ) :
    (g.comp f).weightMap n = (g.weightMap n).comp (f.weightMap n) := rfl

@[simp] theorem weightMap_id (L : MHS U) (n : ℤ) :
    (id L).weightMap n = LinearMap.id := rfl

/-- The induced map on the nth rational weight graded piece. -/
def grWeightMap (n : ℤ) : Filtered.Graded L.W n →ₗ[ℚ] Filtered.Graded M.W n :=
  Filtered.gradedMap (f := f.toLinearMap) (A := L.W) (B := M.W) f.mapW n

@[simp] theorem grWeightMap_mk (n : ℤ) (x : L.W n) :
    f.grWeightMap n ((Filtered.previous L.W n).mkQ x) =
      (Filtered.previous M.W n).mkQ (f.weightMap n x) := rfl

/-- The restriction of the complexified map to the pth Hodge subspace. -/
def hodgeMap (p : ℤ) : L.F p →ₗ[ℂ] M.F p :=
  Filtered.levelMap (f := f.toLinearMap.baseChange ℂ) (A := L.F) (B := M.F) f.mapF p

/-- Exactness at the middle weight subspace does not require either end condition. -/
theorem weight_exact (he : Function.Exact f.toLinearMap g.toLinearMap) (n : ℤ) :
    Function.Exact (f.weightMap n) (g.weightMap n) :=
  Filtered.level_exact f.isStrictW g.isStrictW.preserves he n

/-- Applying any rational weight step to a short exact sequence preserves short exactness. -/
theorem weight_shortExact (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) (hs : Function.Surjective g.toLinearMap)
    (n : ℤ) :
    Function.Injective (f.weightMap n) ∧ Function.Exact (f.weightMap n) (g.weightMap n) ∧
    Function.Surjective (g.weightMap n) :=
  Filtered.level_shortExact f.isStrictW g.isStrictW hi he hs n

/-- Taking the nth associated graded for weights preserves short exactness. -/
theorem grWeight_shortExact (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) (hs : Function.Surjective g.toLinearMap)
    (n : ℤ) :
    Function.Injective (f.grWeightMap n) ∧ Function.Exact (f.grWeightMap n) (g.grWeightMap n) ∧
    Function.Surjective (g.grWeightMap n) :=
  Filtered.graded_shortExact M.monoW f.isStrictW g.isStrictW hi he hs n

/-- The Hodge steps are exact over ℂ, starting from exactness over ℚ. -/
theorem hodge_shortExact (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) (hs : Function.Surjective g.toLinearMap)
    (p : ℤ) :
    Function.Injective (f.hodgeMap p) ∧ Function.Exact (f.hodgeMap p) (g.hodgeMap p) ∧
    Function.Surjective (g.hodgeMap p) :=
  Filtered.level_shortExact f.isStrictF g.isStrictF
    ((Module.FaithfullyFlat.lTensor_injective_iff_injective ℚ ℂ _).mpr hi)
    ((Module.FaithfullyFlat.lTensor_exact_iff_exact ℚ ℂ _ _).mpr he)
    ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective ℚ ℂ _).mpr hs) p

end StackMHS.MHS.Hom
