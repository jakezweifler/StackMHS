module

public import Mathlib.Algebra.Exact.Basic

/-!
# Strict filtered maps and short exact sequences

We use integer-indexed families of submodules. Restriction to a single level needs
no monotonicity, so the lemmas here also apply to decreasing filtrations. Strictness
is the image equality of Deligne, *Théorie de Hodge II*, §1.1. It implies that
elements of the image in any specified level have lifts in that level.

This file uses ordinary linear maps over a ring and needs no dimension bounds.
-/

@[expose] public section

namespace StackMHS.Filtered

variable {K U V Z : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

/-- A filtration on a submodule by intersection with ambient levels. -/
def induced (W : ℤ → Submodule K V) (S : Submodule K V) (n : ℤ) : Submodule K S :=
  (W n).submoduleOf S

/-- A filtration on a quotient by images of ambient levels. -/
def quotient (W : ℤ → Submodule K V) (S : Submodule K V) (n : ℤ) : Submodule K (V ⧸ S) :=
  (W n).map S.mkQ

/-- A linear map preserves the filtrations if it preserves each level. -/
def Preserves (A : ℤ → Submodule K U) (B : ℤ → Submodule K V) (f : U →ₗ[K] V) : Prop :=
  ∀ n, (A n).map f ≤ B n

/-- Strictness asserts agreement of the quotient and induced filtrations on the image. -/
def IsStrict (A : ℤ → Submodule K U) (B : ℤ → Submodule K V) (f : U →ₗ[K] V) : Prop :=
  ∀ n, (A n).map f = LinearMap.range f ⊓ B n

variable {A : ℤ → Submodule K U} {B : ℤ → Submodule K V} {C : ℤ → Submodule K Z}
  {f : U →ₗ[K] V} {g : V →ₗ[K] Z}

theorem induced_mono (hB : Monotone B) (S : Submodule K V) : Monotone (induced B S) :=
  fun _ _ h => Submodule.comap_mono (hB h)

theorem quotient_mono (hB : Monotone B) (S : Submodule K V) : Monotone (quotient B S) :=
  fun _ _ h => Submodule.map_mono (hB h)

theorem induced_anti (hB : Antitone B) (S : Submodule K V) : Antitone (induced B S) :=
  fun _ _ h => Submodule.comap_mono (hB h)

theorem quotient_anti (hB : Antitone B) (S : Submodule K V) : Antitone (quotient B S) :=
  fun _ _ h => Submodule.map_mono (hB h)

theorem strict_id (A : ℤ → Submodule K U) : IsStrict A A LinearMap.id :=
  fun _ => by simp

theorem strict_subtype (B : ℤ → Submodule K V) (S : Submodule K V) :
    IsStrict (induced B S) B S.subtype :=
  fun n => Submodule.map_comap_eq S.subtype (B n)

theorem strict_mkQ (B : ℤ → Submodule K V) (S : Submodule K V) :
    IsStrict B (quotient B S) S.mkQ := by
  intro n
  rw [S.range_mkQ, top_inf_eq]
  rfl

theorem IsStrict.preserves (hf : IsStrict A B f) : Preserves A B f :=
  fun n => (hf n).le.trans inf_le_right

theorem Preserves.mem (hf : Preserves A B f) {n : ℤ} {x : U} (hx : x ∈ A n) :
    f x ∈ B n :=
  hf n ⟨x, hx, rfl⟩

theorem Preserves.comp (hg : Preserves B C g) (hf : Preserves A B f) :
    Preserves A C (g.comp f) := by
  intro n
  rw [Submodule.map_comp]
  exact (Submodule.map_mono (hf n)).trans (hg n)

/-- Strictness provides a lift at the correct filtration level. -/
theorem IsStrict.exists_preimage (hf : IsStrict A B f) {n : ℤ} {y : V}
    (hy : y ∈ LinearMap.range f) (hn : y ∈ B n) : ∃ x ∈ A n, f x = y := by
  change y ∈ (A n).map f
  rw [hf n]
  exact ⟨hy, hn⟩

/-- The actual linear map between the two level submodules. -/
def levelMap (hf : Preserves A B f) (n : ℤ) : A n →ₗ[K] B n :=
  f.restrict (fun _ h => hf.mem h)

@[simp] theorem coe_levelMap (hf : Preserves A B f) (n : ℤ) (x : A n) :
    (levelMap hf n x : V) = f x := rfl

@[simp] theorem levelMap_id (A : ℤ → Submodule K U) (n : ℤ) :
    levelMap (strict_id A).preserves n = LinearMap.id := rfl

theorem levelMap_comp (hg : Preserves B C g) (hf : Preserves A B f) (n : ℤ) :
    levelMap (hg.comp hf) n = (levelMap hg n).comp (levelMap hf n) := rfl

theorem level_injective (hf : Preserves A B f) (hi : Function.Injective f) (n : ℤ) :
    Function.Injective (levelMap hf n) :=
  fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

theorem level_surjective (hf : IsStrict A B f) (hs : Function.Surjective f) (n : ℤ) :
    Function.Surjective (levelMap hf.preserves n) := by
  intro y
  obtain ⟨x, hx, he⟩ := hf.exists_preimage (hs y) y.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- Only the first arrow must be strict for exactness at the middle level. -/
theorem level_exact (hf : IsStrict A B f) (hg : Preserves B C g) (he : Function.Exact f g)
    (n : ℤ) : Function.Exact (levelMap hf.preserves n) (levelMap hg n) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hf.exists_preimage ((he y).mp (congrArg Subtype.val hy)) y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero x)

/-- Restricting a short exact sequence with strict arrows to any level is short exact. -/
theorem level_shortExact (hf : IsStrict A B f) (hg : IsStrict B C g)
    (hi : Function.Injective f) (he : Function.Exact f g) (hs : Function.Surjective g)
    (n : ℤ) :
    Function.Injective (levelMap hf.preserves n) ∧
    Function.Exact (levelMap hf.preserves n) (levelMap hg.preserves n) ∧
    Function.Surjective (levelMap hg.preserves n) :=
  ⟨level_injective hf.preserves hi n, level_exact hf hg.preserves he n, level_surjective hg hs n⟩

/-- The intersection and quotient filtrations give short exact sequences at every level. -/
theorem induced_quotient_shortExact (B : ℤ → Submodule K V) (S : Submodule K V) (n : ℤ) :
    Function.Injective (levelMap (strict_subtype B S).preserves n) ∧
    Function.Exact (levelMap (strict_subtype B S).preserves n)
      (levelMap (strict_mkQ B S).preserves n) ∧
    Function.Surjective (levelMap (strict_mkQ B S).preserves n) :=
  level_shortExact (strict_subtype B S) (strict_mkQ B S)
    S.subtype_injective (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective n

end StackMHS.Filtered
