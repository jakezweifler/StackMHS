module

public import StackMHS.Hodge.SingularAction
public import StackMHS.Hodge.Factor

/-!
# Exactness on fixed mixed Hodge substructures

Restrict equivariant morphisms to invariants. For a finite group the
restriction preserves exactness over ℚ, by averaging a lift through
the middle kernel. The original morphism need only be equivariant for
the induced action on the underlying rational space.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS.Hom

variable {G : Type*} [Group G] {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    {M : MHS U} {N : MHS V} {P : MHS W}
    (f : Hom M N) (ρ : Representation ℚ G U) (σ : Representation ℚ G V)
    (hρ : M.IsSub ρ.invariants) (hσ : N.IsSub σ.invariants)
    (hf : ∀ g x, f (ρ g x) = σ g (f x))

/-- Restrict a Hodge morphism to the invariant subspaces. -/
def fixed (hf : ∀ g x, f (ρ g x) = σ g (f x)) : Hom hρ.sub hσ.sub :=
  (f.comp hρ.inclusion).liftSub hσ (by
    rintro _ ⟨x, rfl⟩ g
    exact (hf g x.val).symm.trans (congrArg f (x.property g)))

@[simp] theorem fixed_apply (x : ρ.invariants) :
    (f.fixed ρ σ hρ hσ hf x).val = f x.val := rfl

include hf in
theorem mem_invariants_iff (hi : Function.Injective f.toLinearMap) (x : U) :
    f x ∈ σ.invariants ↔ x ∈ ρ.invariants := by
  constructor
  · intro h g
    exact hi ((hf g x).trans (h g))
  · intro h g
    exact (hf g x).symm.trans (congrArg f (h g))

theorem fixed_bijective (hb : Function.Bijective f.toLinearMap) :
    Function.Bijective (f.fixed ρ σ hρ hσ hf).toLinearMap := by
  constructor
  · intro x y h
    exact Subtype.ext (hb.1 (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := hb.2 y.val
    exact ⟨⟨x, (f.mem_invariants_iff ρ σ hf hb.1 x).mp (hx.symm ▸ y.property)⟩,
      Subtype.ext hx⟩

variable [Finite G]

include hf in
theorem map_rationalAverage (x : U) :
    f (rationalAverage ρ x) = rationalAverage σ (f x) := by
  let := Fintype.ofFinite G
  rw [rationalAverage_apply, rationalAverage_apply, map_smul, map_sum]
  exact congrArg ((Fintype.card G : ℚ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ => hf g x)

theorem fixed_exact (k : Hom N P) (τ : Representation ℚ G W)
    (hτ : P.IsSub τ.invariants) (hk : ∀ g y, k (σ g y) = τ g (k y))
    (he : Function.Exact f.toLinearMap k.toLinearMap) :
    Function.Exact (f.fixed ρ σ hρ hσ hf).toLinearMap
      (k.fixed σ τ hσ hτ hk).toLinearMap := by
  intro y
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val h)
    refine ⟨⟨rationalAverage ρ x, rationalAverage_mem _ _⟩, Subtype.ext ?_⟩
    exact (f.map_rationalAverage ρ σ hf x).trans
      ((congrArg (rationalAverage σ) hx).trans (rationalAverage_fixed σ y.val y.property))
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((he _).mpr ⟨x.val, rfl⟩)

end StackMHS.MHS.Hom
