module

public import StackMHS.Boundary.DualComplex

/-!
# Computing cohomology from a presentation of the cycles

Identify a term of a rational cochain complex with V, and suppose the
cycles correspond to the image of an injection W → V. If the preceding
differential corresponds to a map U → W, the cohomology is canonically
W modulo its image. The formulas track the class of each element of W.
-/

@[expose] public noncomputable section

universe u

namespace StackMHS.Boundary.Cochain

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]
  (K : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)

section Cycles

variable (e : K.X n ≃ₗ[ℚ] V) (f : W →ₗ[ℚ] V) (hf : Function.Injective f)
  (hem : ∀ x : K.X n, K.d n (n + 1) x = 0 ↔ e x ∈ LinearMap.range f)

include hem in
theorem cycles_range :
    LinearMap.range (e.toLinearMap.comp (K.iCycles n).hom) = LinearMap.range f := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact (hem _).mp (cycle_d K n (n + 1) a)
  · intro hx
    have h : K.d n ((ComplexShape.up ℕ).next n) (e.symm x) = 0 := by
      rw [(ComplexShape.up ℕ).next_eq' (show n + 1 = n + 1 by rfl)]
      exact (hem _).mpr (by rwa [LinearEquiv.apply_symm_apply])
    obtain ⟨z, hz⟩ := exists_cycle K n _ h
    refine ⟨z, ?_⟩
    change e (K.iCycles n z) = x
    rw [hz, LinearEquiv.apply_symm_apply]

/-- Send a cycle to the corresponding element of W. -/
def cycles : K.cycles n ≃ₗ[ℚ] W :=
  (LinearEquiv.ofInjective (e.toLinearMap.comp (K.iCycles n).hom)
    (e.injective.comp (iCycles_injective K n))).trans <|
    (LinearEquiv.ofEq _ _ (cycles_range K n e f hem)).trans
      (LinearEquiv.ofInjective f hf).symm

@[simp] theorem cycles_symm_apply (x : W) :
    e (K.iCycles n ((cycles K n e f hf hem).symm x)) = f x := by
  let q := LinearEquiv.ofInjective (e.toLinearMap.comp (K.iCycles n).hom)
    (e.injective.comp (iCycles_injective K n))
  let y := (LinearEquiv.ofEq _ _ (cycles_range K n e f hem)).symm
    (LinearEquiv.ofInjective f hf x)
  exact congrArg Subtype.val (q.apply_symm_apply y)

@[simp] theorem cycles_apply (z : K.cycles n) :
    f (cycles K n e f hf hem z) = e (K.iCycles n z) := by
  rw [← cycles_symm_apply K n e f hf hem, LinearEquiv.symm_apply_apply]

end Cycles

/-- In degree zero there are no incoming boundaries. -/
def initial (e : K.X 0 ≃ₗ[ℚ] V) (f : W →ₗ[ℚ] V) (hf : Function.Injective f)
    (hem : ∀ x : K.X 0, K.d 0 1 x = 0 ↔ e x ∈ LinearMap.range f) :
    K.homology 0 ≃ₗ[ℚ] W := by
  have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i)
  have h := K.shape 0 0 (by intro h; exact Nat.succ_ne_zero 0 h)
  exact (K.isoHomologyπ 0 0 hp h).symm.toLinearEquiv.trans (cycles K 0 e f hf hem)

section Positive

variable (e : K.X (n + 1) ≃ₗ[ℚ] V) (f : W →ₗ[ℚ] V) (hf : Function.Injective f)
  (hem : ∀ x : K.X (n + 1), K.d (n + 1) (n + 2) x = 0 ↔ e x ∈ LinearMap.range f)
  (b : K.X n ≃ₗ[ℚ] U) (k : U →ₗ[ℚ] W)
  (hd : ∀ x : K.X n, e (K.d n (n + 1) x) = f (k (b x)))

/-- The cohomology class of an element of W. -/
def classOf : W →ₗ[ℚ] K.homology (n + 1) :=
  (K.homologyπ (n + 1)).hom.comp (cycles K (n + 1) e f hf hem).symm.toLinearMap

theorem classOf_surjective : Function.Surjective (classOf K n e f hf hem) :=
  (homologyπ_surjective _ _).comp (cycles K (n + 1) e f hf hem).symm.surjective

include hd in
theorem classOf_ker : LinearMap.ker (classOf K n e f hf hem) = LinearMap.range k := by
  ext x
  rw [LinearMap.mem_ker]
  change K.homologyπ (n + 1) ((cycles K (n + 1) e f hf hem).symm x) = 0 ↔ _
  have hp : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  rw [homologyπ_eq_zero_iff, hp]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨b a, hf ?_⟩
    rw [← hd]
    exact (congrArg e ha).trans (cycles_symm_apply K (n + 1) e f hf hem x)
  · rintro ⟨a, rfl⟩
    refine ⟨b.symm a, e.injective ?_⟩
    change e (K.d n (n + 1) (b.symm a)) = _
    rw [hd, LinearEquiv.apply_symm_apply, cycles_symm_apply]

/-- Quotient presentation of the actual cohomology group. -/
def quotient (hd : ∀ x : K.X n, e (K.d n (n + 1) x) = f (k (b x))) :
    K.homology (n + 1) ≃ₗ[ℚ] W ⧸ LinearMap.range k :=
  ((classOf K n e f hf hem).quotKerEquivOfSurjective
    (classOf_surjective K n e f hf hem)).symm.trans
    (Submodule.quotEquivOfEq _ _ (classOf_ker K n e f hf hem b k hd))

@[simp] theorem quotient_classOf (x : W) :
    quotient K n e f hf hem b k hd (classOf K n e f hf hem x) = (LinearMap.range k).mkQ x := by
  rw [quotient, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

end Positive

end StackMHS.Boundary.Cochain
