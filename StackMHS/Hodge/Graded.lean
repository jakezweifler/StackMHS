module

public import StackMHS.Hodge.FilteredExact

/-!
# Associated graded pieces of an increasing integer filtration

For an increasing filtration the previous step is `W (n - 1)`, as in mathlib's
`IsFiltration.mk_int`. We take its intersection with `W n` via
`Submodule.submoduleOf` to work directly with a submodule of the level space.

The short exactness proof passes from level maps to quotients using
`Function.Exact.exact_mapQ_iff`. Strictness of the second arrow gives the lift
in the previous level needed to apply this criterion.
-/

@[expose] public section

namespace StackMHS.Filtered

variable {K U V Z : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

/-- The previous filtration step as a submodule of the current step. -/
abbrev previous (A : ℤ → Submodule K U) (n : ℤ) : Submodule K (A n) :=
  (A (n - 1)).submoduleOf (A n)

/-- The degree `n` associated graded space `A n / A (n - 1)` for an increasing filtration. -/
abbrev Graded (A : ℤ → Submodule K U) (n : ℤ) :=
  (A n) ⧸ previous A n

variable {A : ℤ → Submodule K U} {B : ℤ → Submodule K V} {C : ℤ → Submodule K Z}
  {f : U →ₗ[K] V} {g : V →ₗ[K] Z}

theorem previous_le_comap (hf : Preserves A B f) (n : ℤ) :
    previous A n ≤ (previous B n).comap (levelMap hf n) :=
  fun x h => hf.mem (n := n - 1) (x := (x : U)) h

/-- The degree `n` map on associated graded spaces induced by a filtered map. -/
def gradedMap (hf : Preserves A B f) (n : ℤ) : Graded A n →ₗ[K] Graded B n :=
  (previous A n).mapQ (previous B n) (levelMap hf n) (previous_le_comap hf n)

@[simp] theorem gradedMap_mk (hf : Preserves A B f) (n : ℤ) (x : A n) :
    gradedMap hf n ((previous A n).mkQ x) = (previous B n).mkQ (levelMap hf n x) := rfl

@[simp] theorem gradedMap_id (A : ℤ → Submodule K U) (n : ℤ) :
    gradedMap (strict_id A).preserves n = LinearMap.id :=
  Submodule.mapQ_id (previous A n) (previous_le_comap (strict_id A).preserves n)

theorem gradedMap_comp (hg : Preserves B C g) (hf : Preserves A B f) (n : ℤ) :
    gradedMap (hg.comp hf) n = (gradedMap hg n).comp (gradedMap hf n) :=
  Submodule.mapQ_comp _ _ _ (levelMap hf n) (levelMap hg n)
    (previous_le_comap hf n) (previous_le_comap hg n)

/-- Injectivity and strictness let one detect membership in the previous step. -/
theorem comap_previous (hf : IsStrict A B f) (hi : Function.Injective f) (n : ℤ) :
    (previous B n).comap (levelMap hf.preserves n) = previous A n := by
  refine le_antisymm ?_ (previous_le_comap hf.preserves n)
  intro x hx
  change f x ∈ B (n - 1) at hx
  obtain ⟨y, hy, hxy⟩ := hf.exists_preimage (LinearMap.mem_range_self f x) hx
  change (x : U) ∈ A (n - 1)
  rwa [← hi hxy]

theorem graded_injective (hf : IsStrict A B f) (hi : Function.Injective f) (n : ℤ) :
    Function.Injective (gradedMap hf.preserves n) := by
  rw [← LinearMap.ker_eq_bot, gradedMap, Submodule.ker_mapQ, comap_previous hf hi,
    Submodule.mkQ_map_self]

theorem graded_surjective (hg : IsStrict B C g) (hs : Function.Surjective g) (n : ℤ) :
    Function.Surjective (gradedMap hg.preserves n) := by
  rw [← LinearMap.range_eq_top, gradedMap, Submodule.range_mapQ,
    LinearMap.range_eq_top.mpr (level_surjective hg hs n), Submodule.map_top,
    Submodule.range_mkQ]

/-- Of the three monotonicity hypotheses, the argument only needs the middle one. -/
theorem graded_exact (hB : Monotone B) (hf : IsStrict A B f) (hg : IsStrict B C g)
    (he : Function.Exact f g) (n : ℤ) :
    Function.Exact (gradedMap hf.preserves n) (gradedMap hg.preserves n) := by
  refine ((level_exact hf hg.preserves he n).exact_mapQ_iff
    (previous_le_comap hf.preserves n) (previous_le_comap hg.preserves n)).mpr ?_
  rintro z ⟨⟨y, rfl⟩, hz⟩
  change g y ∈ C (n - 1) at hz
  obtain ⟨x, hx, hxy⟩ := hg.exists_preimage (LinearMap.mem_range_self g y) hz
  exact ⟨⟨x, hB (show n - 1 ≤ n by omega) hx⟩, hx, Subtype.ext hxy⟩

/-- A short exact sequence with strict arrows gives short exact associated graded pieces. -/
theorem graded_shortExact (hB : Monotone B) (hf : IsStrict A B f) (hg : IsStrict B C g)
    (hi : Function.Injective f) (he : Function.Exact f g) (hs : Function.Surjective g)
    (n : ℤ) :
    Function.Injective (gradedMap hf.preserves n) ∧
    Function.Exact (gradedMap hf.preserves n) (gradedMap hg.preserves n) ∧
    Function.Surjective (gradedMap hg.preserves n) :=
  ⟨graded_injective hf hi n, graded_exact hB hf hg he n, graded_surjective hg hs n⟩

/-- Example for the canonical maps associated to a subspace and its quotient. -/
theorem graded_induced_quotient_shortExact (hB : Monotone B) (S : Submodule K V) (n : ℤ) :
    Function.Injective (gradedMap (strict_subtype B S).preserves n) ∧
    Function.Exact (gradedMap (strict_subtype B S).preserves n)
      (gradedMap (strict_mkQ B S).preserves n) ∧
    Function.Surjective (gradedMap (strict_mkQ B S).preserves n) :=
  graded_shortExact hB (strict_subtype B S) (strict_mkQ B S)
    S.subtype_injective (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective n

end StackMHS.Filtered
