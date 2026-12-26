module

public import StackMHS.Boundary.Singular

/-!
# The augmented boundary complex of one smooth divisor

For a map of spaces u : D → X take X at the augmentation, D on the
vertices, and no higher ordered branches. In the geometric application
D is a smooth boundary divisor. Its different components need not be
connected to one another. The resulting complex has one vertex per
path component of D, mapping to the corresponding component of X.
It also covers the empty boundary and disconnected ambient spaces.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.TopBranches

variable {D X : Type} [TopologicalSpace D] [TopologicalSpace X] (u : C(D, X))

/-- Only the augmentation and the one-branch space can be nonempty. -/
def pairSpace (_u : C(D, X)) : ℕ → Type
  | 0 => X
  | 1 => D
  | _ + 2 => Empty

instance pairTopology : ∀ n, TopologicalSpace (pairSpace u n)
  | 0 => inferInstanceAs (TopologicalSpace X)
  | 1 => inferInstanceAs (TopologicalSpace D)
  | _ + 2 => inferInstanceAs (TopologicalSpace Empty)

/-- A one-branch point maps to its image under u. -/
def pairPull {m n : ℕ} (f : Fin m ↪ Fin n) : C(pairSpace u n, pairSpace u m) := by
  match m, n with
  | 0, 0 => exact ContinuousMap.id X
  | 0, 1 => exact u
  | 1, 1 => exact ContinuousMap.id D
  | _, _ + 2 => exact ⟨(fun x => nomatch x), continuous_iff_continuousAt.mpr fun x => nomatch x⟩
  | _ + 1, 0 => exact Fin.elim0 (f 0)
  | k + 2, 1 =>
    have : k + 2 ≤ 1 := by simpa using Fintype.card_le_of_embedding f
    omega

theorem pairPull_refl {n : ℕ} (x : pairSpace u n) :
    pairPull u (Function.Embedding.refl _) x = x := by
  match n with
  | 0 | 1 => rfl
  | _ + 2 => exact nomatch x

theorem pairPull_trans {l m n : ℕ}
    (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) (x : pairSpace u n) :
    pairPull u f (pairPull u g x) = pairPull u (f.trans g) x := by
  have hl : l ≤ m := by simpa using Fintype.card_le_of_embedding f
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding g
  match n with
  | 0 => obtain rfl : m = 0 := by omega
         obtain rfl : l = 0 := by omega
         rfl
  | 1 =>
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · obtain rfl : l = 0 := by omega
      rfl
    · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> rfl
  | _ + 2 => exact nomatch x

/-- Symmetric diagram of a single smooth branch locus and its augmentation. -/
def ofMap : TopBranches where
  Space := pairSpace u
  topology := pairTopology u
  pull := pairPull u
  pull_refl := pairPull_refl u
  pull_trans := pairPull_trans u

/-- The vertices are the path components of D. -/
def vertices : (ofMap u).components.Cell 1 ≃ ZerothHomotopy D := Equiv.refl _

/-- The augmentation is indexed by path components of X. -/
def augmentations : (ofMap u).components.Cell 0 ≃ ZerothHomotopy X := Equiv.refl _

@[simp] theorem vertex_face (x : D) :
    (ofMap u).components.face 0 ((ofMap u).component (n := 1) x) =
      (ofMap u).component (n := 0) (u x) := rfl

instance noHigherBranches (n : ℕ) : IsEmpty ((ofMap u).components.Cell (n + 2)) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact nomatch x

theorem finite_cells [Finite (ZerothHomotopy X)] [Finite (ZerothHomotopy D)]
    (n : ℕ) : Finite ((ofMap u).components.Cell n) := by
  match n with
  | 0 => exact Finite.of_equiv _ (augmentations u).symm
  | 1 => exact Finite.of_equiv _ (vertices u).symm
  | _ + 2 => infer_instance

section Cohomology

/-- Restriction to the low cochain groups of the diagram. -/
def lowEquiv (n : ℕ) (hn : n ≤ 1) :
    (ofMap u).singularCochains.X n ≃ₗ[ℚ] cohom ℚ ((ofMap u).Space n) 0 where
  toFun a := a.val
  invFun a := (ofMap u).lowClass hn a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev atZero : (ofMap u).singularCochains.X 0 ≃ₗ[ℚ] cohom ℚ X 0 :=
  lowEquiv u 0 (by decide)

abbrev atOne : (ofMap u).singularCochains.X 1 ≃ₗ[ℚ] cohom ℚ D 0 :=
  lowEquiv u 1 le_rfl

theorem d_zero (a : (ofMap u).singularCochains.X 0) :
    atOne u ((ofMap u).singularCochains.d 0 1 a) = pullH ℚ u 0 (atZero u a) := by
  rw [(ofMap u).singularCochains_d]
  exact (ofMap u).differential_zero a.val

theorem higher_term_zero (n : ℕ) (x : (ofMap u).singularCochains.X (n + 2)) : x = 0 := by
  apply Subtype.ext
  apply value_ext
  intro a
  exact nomatch a

theorem higher_homology_zero (n : ℕ) (x : (ofMap u).singularCochains.homology (n + 2)) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  rw [higher_term_zero u n ((ofMap u).singularCochains.iCycles (n + 2) z)]
  exact Submodule.zero_mem _

/-- Augmentation cycles are exactly the classes restricting to zero on D. -/
def zeroCycles :
    (ofMap u).singularCochains.cycles 0 →ₗ[ℚ] LinearMap.ker (pullH ℚ u 0) :=
  ((atZero u).toLinearMap.comp ((ofMap u).singularCochains.iCycles 0).hom).codRestrict _
    (by
      intro z
      apply LinearMap.mem_ker.mpr
      change pullH ℚ u 0 (atZero u ((ofMap u).singularCochains.iCycles 0 z)) = 0
      rw [← d_zero, cycle_d, map_zero])

theorem zeroCycles_bijective : Function.Bijective (zeroCycles u) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    apply iCycles_injective (ofMap u).singularCochains 0
    apply (atZero u).injective
    exact he
  · intro x
    have h : (ofMap u).singularCochains.d 0 1 ((atZero u).symm x.val) = 0 := by
      apply (atOne u).injective
      rw [d_zero, LinearEquiv.apply_symm_apply, map_zero]
      exact x.property
    have hn : (ComplexShape.up ℕ).next 0 = 1 := (ComplexShape.up ℕ).next_eq' rfl
    obtain ⟨z, hz⟩ := exists_cycle (ofMap u).singularCochains 0 ((atZero u).symm x.val)
      (by rw [hn]; exact h)
    refine ⟨z, Subtype.ext ?_⟩
    change atZero u ((ofMap u).singularCochains.iCycles 0 z) = x.val
    rw [hz, LinearEquiv.apply_symm_apply]

/-- The augmented cohomology at zero is the kernel of restriction. -/
def zeroCohomology :
    (ofMap u).singularCochains.homology 0 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ u 0) := by
  have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (fun n => Nat.succ_ne_zero n)
  have h := (ofMap u).singularCochains.shape 0 0 (by intro e; exact Nat.succ_ne_zero 0 e)
  exact ((ofMap u).singularCochains.isoHomologyπ 0 0 hp h).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective _ (zeroCycles_bijective u))

/-- All one-branch cochains are cycles. -/
def oneCycles : (ofMap u).singularCochains.cycles 1 ≃ₗ[ℚ] cohom ℚ D 0 := by
  have hn : (ComplexShape.up ℕ).next 1 = 2 := (ComplexShape.up ℕ).next_eq' rfl
  have h : (ofMap u).singularCochains.d 1 2 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact higher_term_zero u 0 _
  exact ((ofMap u).singularCochains.iCyclesIso 1 2 hn h).toLinearEquiv.trans (atOne u)

theorem oneCycles_apply (z : (ofMap u).singularCochains.cycles 1) :
    oneCycles u z = atOne u ((ofMap u).singularCochains.iCycles 1 z) := rfl

/-- Project degree-zero classes on D to the reduced cohomology of vertices. -/
def oneπ : cohom ℚ D 0 →ₗ[ℚ] (ofMap u).singularCochains.homology 1 :=
  ((ofMap u).singularCochains.homologyπ 1).hom.comp (oneCycles u).symm.toLinearMap

theorem oneπ_surjective : Function.Surjective (oneπ u) :=
  (homologyπ_surjective _ _).comp (oneCycles u).symm.surjective

theorem oneπ_ker : LinearMap.ker (oneπ u) = LinearMap.range (pullH ℚ u 0) := by
  ext a
  have hp : (ComplexShape.up ℕ).prev 1 = 0 := (ComplexShape.up ℕ).prev_eq' rfl
  rw [LinearMap.mem_ker]
  change (ofMap u).singularCochains.homologyπ 1 ((oneCycles u).symm a) = 0 ↔ _
  rw [homologyπ_eq_zero_iff, hp]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨atZero u b, ?_⟩
    rw [← d_zero]
    exact (congrArg (atOne u) hb).trans ((oneCycles u).apply_symm_apply a)
  · rintro ⟨b, hb⟩
    refine ⟨(atZero u).symm b, (atOne u).injective ?_⟩
    change atOne u ((ofMap u).singularCochains.d 0 1 ((atZero u).symm b)) =
      oneCycles u ((oneCycles u).symm a)
    rw [d_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hb]

/-- The augmented cohomology at one is the cokernel of restriction. -/
def oneCohomology :
    (ofMap u).singularCochains.homology 1 ≃ₗ[ℚ] cohom ℚ D 0 ⧸ LinearMap.range (pullH ℚ u 0) :=
  ((oneπ u).quotKerEquivOfSurjective (oneπ_surjective u)).symm.trans
    (Submodule.quotEquivOfEq _ _ (oneπ_ker u))

@[simp] theorem oneCohomology_apply (a : cohom ℚ D 0) :
    oneCohomology u (oneπ u a) = (LinearMap.range (pullH ℚ u 0)).mkQ a := by
  rw [oneCohomology, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

end Cohomology

end StackMHS.Boundary.TopBranches
