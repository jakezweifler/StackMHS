module

public import StackMHS.Boundary.Branches
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Signed permutation coinvariants of ordered cells

Impose the rational relations [σx] = sign(σ)[x] on the free vector space on
ordered cells. The quotient accommodates non-free actions, including cells
carrying an odd symmetry. Its linear dual is precisely the space of alternating
functions on the ordered cells. Compare Chan, Galatius and Payne, *Tropical
curves, graph complexes, and top weight cohomology of M_g*, §2.
-/

@[expose] public noncomputable section

open Module Equiv

universe u v w

namespace StackMHS.Boundary.Branches

variable (B : Branches.{u}) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Formal sums of orderings are taken modulo the signed permutation relations. -/
def relations (n : ℕ) : Submodule ℚ (B.Cell n →₀ ℚ) :=
  Submodule.span ℚ {z | ∃ (σ : Perm (Fin n)) (x : B.Cell n),
    z = Finsupp.single (B.relabel σ x) 1 - permSign σ • Finsupp.single x 1}

/-- The signed coinvariant space in augmented degree n. -/
abbrev Chains (n : ℕ) := (B.Cell n →₀ ℚ) ⧸ B.relations n

/-- The chain represented by one ordered cell. -/
def generator (x : B.Cell n) : B.Chains n := (B.relations n).mkQ (Finsupp.single x 1)

@[simp] theorem generator_relabel (σ : Perm (Fin n)) (x : B.Cell n) :
    B.generator (B.relabel σ x) = permSign σ • B.generator x := by
  rw [← sub_eq_zero, generator, generator, ← map_smul, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨σ, x, rfl⟩

/-- A cell with an odd stabilizer vanishes over ℚ. -/
theorem generator_eq_zero_of_odd {σ : Perm (Fin n)} {x : B.Cell n}
    (hσ : permSign σ = -1) (hx : B.relabel σ x = x) : B.generator x = 0 := by
  have h := B.generator_relabel σ x
  rw [hx, hσ, neg_one_smul] at h
  have h₂ : (2 : ℚ) • B.generator x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- A linear map on chains is determined by its values on ordered cells. -/
theorem chains_ext {f g : B.Chains n →ₗ[ℚ] V}
    (h : ∀ x, f (B.generator x) = g (B.generator x)) : f = g := by
  suffices he : f.comp (B.relations n).mkQ = g.comp (B.relations n).mkQ by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (B.relations n).mkQ_surjective z
    exact DFunLike.congr_fun he w
  apply Finsupp.lhom_ext
  intro x a
  rw [show Finsupp.single x a = a • Finsupp.single x (1 : ℚ) by simp,
    map_smul, map_smul]
  exact congrArg (a • ·) (h x)

/-- The universal property of signed coinvariants. -/
def lift (f : B.Cell n → V)
    (hf : ∀ (σ : Perm (Fin n)) x, f (B.relabel σ x) = permSign σ • f x) :
    B.Chains n →ₗ[ℚ] V :=
  (B.relations n).liftQ (Finsupp.linearCombination ℚ f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_smul, Finsupp.linearCombination_single, one_smul, hf, sub_self])

@[simp] theorem lift_generator (f : B.Cell n → V)
    (hf : ∀ (σ : Perm (Fin n)) x, f (B.relabel σ x) = permSign σ • f x) (x : B.Cell n) :
    B.lift f hf (B.generator x) = f x := by
  simp [lift, generator, Submodule.mkQ_apply]

/-- Finite collections of cells give finite-dimensional rational chain groups. -/
instance finiteDimensional_chains [Finite (B.Cell n)] : FiniteDimensional ℚ (B.Chains n) :=
  FiniteDimensional.of_surjective _ (B.relations n).mkQ_surjective

/-- If there are no cells, every chain vanishes. -/
theorem chains_eq_zero [IsEmpty (B.Cell n)] (z : B.Chains n) : z = 0 := by
  have h : (LinearMap.id : B.Chains n →ₗ[ℚ] B.Chains n) = 0 :=
    B.chains_ext fun x => isEmptyElim x
  exact DFunLike.congr_fun h z

/-- Alternating functions on the ordered cells in augmented degree n. -/
def alternating (n : ℕ) : Submodule ℚ (B.Cell n → ℚ) where
  carrier := {f | ∀ (σ : Perm (Fin n)) x, f (B.relabel σ x) = permSign σ * f x}
  zero_mem' := by intro σ x; simp
  add_mem' := by
    intro f g hf hg σ x
    simp only [Pi.add_apply, hf σ x, hg σ x, mul_add]
  smul_mem' := by
    intro a f hf σ x
    simp only [Pi.smul_apply, smul_eq_mul, hf σ x, mul_left_comm]

theorem mem_alternating {f : B.Cell n → ℚ} :
    f ∈ B.alternating n ↔ ∀ (σ : Perm (Fin n)) x,
      f (B.relabel σ x) = permSign σ * f x := Iff.rfl

/-- Duality of signed coinvariants and alternating cochains, by evaluation. -/
def dualChainsEquiv (n : ℕ) : Dual ℚ (B.Chains n) ≃ₗ[ℚ] B.alternating n where
  toFun φ := ⟨fun x => φ (B.generator x), by
    intro σ x
    simp only [generator_relabel, map_smul, smul_eq_mul]⟩
  invFun a := B.lift a.val a.property
  left_inv φ := B.chains_ext fun x => B.lift_generator _ _ x
  right_inv a := Subtype.ext (funext fun x => B.lift_generator _ _ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dualChainsEquiv_apply (φ : Dual ℚ (B.Chains n)) (x : B.Cell n) :
    (B.dualChainsEquiv n φ).val x = φ (B.generator x) := rfl

@[simp] theorem dualChainsEquiv_symm_generator (a : B.alternating n) (x : B.Cell n) :
    (B.dualChainsEquiv n).symm a (B.generator x) = a.val x :=
  B.lift_generator a.val a.property x

/-- Cochains also vanish at cells fixed by odd permutations. -/
theorem alternating_eq_zero_of_odd {σ : Perm (Fin n)} {x : B.Cell n}
    (hσ : permSign σ = -1) (hx : B.relabel σ x = x) (a : B.alternating n) : a.val x = 0 := by
  rw [← B.dualChainsEquiv_symm_generator a x, B.generator_eq_zero_of_odd hσ hx, map_zero]

/-- The augmentation and vertex chains have no sign relations. -/
theorem relations_eq_bot (hn : n ≤ 1) : B.relations n = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, x, rfl⟩
  rw [perm_eq_one_of_le_one σ hn]
  simp

theorem alternating_eq_top (hn : n ≤ 1) : B.alternating n = ⊤ := by
  apply top_unique
  intro f _ σ x
  rw [perm_eq_one_of_le_one σ hn, relabel_one, permSign_one, one_mul]

namespace Hom

variable {B : Branches.{u}} {D : Branches.{v}} {E : Branches.{w}}

/-- The map induced on signed coinvariants. -/
def onChains (f : Hom B D) (n : ℕ) : B.Chains n →ₗ[ℚ] D.Chains n :=
  B.lift (fun x => D.generator (f.app n x))
    (fun σ x => by rw [app_relabel, generator_relabel])

@[simp] theorem onChains_generator (f : Hom B D) (x : B.Cell n) :
    f.onChains n (B.generator x) = D.generator (f.app n x) :=
  B.lift_generator _ _ x

@[simp] theorem onChains_id (B : Branches.{u}) (n : ℕ) :
    (id B).onChains n = LinearMap.id := by
  apply B.chains_ext
  intro x
  rw [onChains_generator]
  rfl

@[simp] theorem onChains_comp (g : Hom D E) (f : Hom B D) (n : ℕ) :
    (g.comp f).onChains n = (g.onChains n).comp (f.onChains n) := by
  apply B.chains_ext
  intro x
  rw [LinearMap.comp_apply, onChains_generator, onChains_generator, onChains_generator]
  rfl

/-- Pullback of alternating functions. -/
def onAlternating (f : Hom B D) (n : ℕ) : D.alternating n →ₗ[ℚ] B.alternating n where
  toFun a := ⟨a.val ∘ f.app n, by
    intro σ x
    simp only [Function.comp_apply, app_relabel]
    exact a.property σ (f.app n x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem onAlternating_apply (f : Hom B D) (a : D.alternating n) (x : B.Cell n) :
    (f.onAlternating n a).val x = a.val (f.app n x) := rfl

theorem dualChainsEquiv_natural (f : Hom B D) (φ : Dual ℚ (D.Chains n)) :
    B.dualChainsEquiv n ((f.onChains n).dualMap φ) =
      f.onAlternating n (D.dualChainsEquiv n φ) := by
  apply Subtype.ext
  funext x
  rw [dualChainsEquiv_apply, LinearMap.dualMap_apply, onChains_generator,
    onAlternating_apply, dualChainsEquiv_apply]

end Hom

end StackMHS.Boundary.Branches
