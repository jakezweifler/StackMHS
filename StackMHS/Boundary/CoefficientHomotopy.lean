module

public import StackMHS.Boundary.TupleHomotopy
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Signed averaging with arbitrary rational coefficient spaces

Take an augmented diagram of rational vector spaces covariant for all
functions of finite sets, for instance the cohomology of full powers of
a branch map in any fixed degree. Evaluation embeds this diagram into
scalar functions on the diagram of dual spaces. The universal operators
of `TupleHomotopy` preserve the embedded diagram because each is a finite
linear combination of reindexings. Thus the homotopy for scalar functions
gives a deformation retraction onto the sign subspaces in every degree.
No dimension bound on the coefficient spaces is required.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

universe u v

namespace StackMHS.Boundary

/-- An augmented covariant diagram of rational coefficient spaces on finite sets. -/
structure CoefficientDiagram where
  obj : ℕ → ModuleCat.{u} ℚ
  map {m n : ℕ} : (Fin m → Fin n) → obj m →ₗ[ℚ] obj n
  map_id {n : ℕ} (x : obj n) : map id x = x
  map_comp {l m n : ℕ} (f : Fin l → Fin m) (g : Fin m → Fin n) (x : obj l) :
    map g (map f x) = map (g ∘ f) x

namespace CoefficientDiagram

open Branches

variable (D : CoefficientDiagram.{u}) {n : ℕ}

/-- A tuple is now a linear functional on the coefficients at that arity. -/
abbrev dual : TupleDiagram.{u} where
  Cell n := Module.Dual ℚ (D.obj n)
  pull f φ := φ.comp (D.map f)
  pull_id φ := LinearMap.ext fun x => congrArg φ (D.map_id x)
  pull_comp f g φ := LinearMap.ext fun x => congrArg φ (D.map_comp f g x)

/-- Evaluation as a function on all dual tuples. -/
def eval (n : ℕ) : D.obj n →ₗ[ℚ] (D.dual.Cell n → ℚ) where
  toFun x φ := φ x
  map_add' x y := funext fun φ => φ.map_add x y
  map_smul' r x := funext fun φ => φ.map_smul r x

theorem eval_injective (n : ℕ) : Function.Injective (D.eval n) :=
  fun _ _ h => Module.eval_apply_injective ℚ (LinearMap.ext (congrFun h))

/-- The rational subspace on which a relabelling acts by its sign. -/
def alternating (n : ℕ) : Submodule ℚ (D.obj n) :=
  (D.dual.branches.alternating n).comap (D.eval n)

theorem mem_alternating {x : D.obj n} :
    x ∈ D.alternating n ↔
      ∀ σ : Perm (Fin n), D.map σ.symm x = permSign σ • x := by
  constructor
  · intro hx σ
    apply D.eval_injective
    rw [map_smul]
    exact funext fun φ => hx σ φ
  · intro hx σ φ
    change φ (D.map σ.symm x) = permSign σ * φ x
    rw [hx, map_smul, smul_eq_mul]

/-- The alternating sum of the cofaces, on the full coefficient spaces. -/
def d (n : ℕ) : D.obj n →ₗ[ℚ] D.obj (n + 1) :=
  ∑ i : Fin (n + 1), faceSign i • D.map i.succAbove

theorem d_apply (x : D.obj n) :
    D.d n x = ∑ i : Fin (n + 1), faceSign i • D.map i.succAbove x := by
  simp only [d, LinearMap.sum_apply, LinearMap.smul_apply]

theorem eval_d (x : D.obj n) :
    D.eval (n + 1) (D.d n x) = D.dual.branches.d n (D.eval n x) := by
  funext φ
  change φ (D.d n x) = _
  rw [d_apply, map_sum, Branches.d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem d_sq (n : ℕ) (x : D.obj n) : D.d (n + 1) (D.d n x) = 0 := by
  apply D.eval_injective
  rw [eval_d, eval_d, Branches.d_sq, map_zero]

theorem d_mem {x : D.obj n} (hx : x ∈ D.alternating n) : D.d n x ∈ D.alternating (n + 1) := by
  change D.eval (n + 1) (D.d n x) ∈ D.dual.branches.alternating (n + 1)
  rw [eval_d]
  let y : D.dual.branches.alternating n := ⟨D.eval n x, hx⟩
  rw [← show y.val = D.eval n x from rfl, ← val_coboundary]
  exact Subtype.property _

/-- Normalized signed averaging, with summand indexed by the direct permutation. -/
def average (n : ℕ) : Module.End ℚ (D.obj n) :=
  (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ • ∑ σ : Perm (Fin n), permSign σ • D.map σ

theorem average_apply (x : D.obj n) :
    D.average n x = (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ •
      ∑ σ : Perm (Fin n), permSign σ • D.map σ x := by
  simp only [average, LinearMap.sum_apply, LinearMap.smul_apply]

theorem eval_average (x : D.obj n) :
    D.eval n (D.average n x) = D.dual.branches.average n (D.eval n x) := by
  funext φ
  change φ (D.average n x) = _
  rw [average_apply, map_smul, smul_eq_mul, map_sum, Branches.average_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem average_mem (x : D.obj n) : D.average n x ∈ D.alternating n := by
  change D.eval n _ ∈ D.dual.branches.alternating n
  rw [eval_average]
  exact Branches.average_mem _ _

theorem average_fixed {x : D.obj n} (hx : x ∈ D.alternating n) : D.average n x = x := by
  apply D.eval_injective
  rw [eval_average]
  exact D.dual.branches.average_fixed hx

theorem average_d (x : D.obj n) : D.average (n + 1) (D.d n x) = D.d n (D.average n x) := by
  apply D.eval_injective
  rw [eval_average, eval_d, eval_d, eval_average, Branches.average_d]

open TupleDiagram

/-- Interpret a universal scalar operator as a finite sum of reindexing maps. -/
def operate (H : Op n) : D.obj (n + 1) →ₗ[ℚ] D.obj n :=
  ∑ f : Fin (n + 1) → Fin n, H (Pi.single f 1) • D.map f

private theorem expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℚ) →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    (∑ i, H (Pi.single i 1) * x i) = H x := by
  have h : ∑ i, x i • Pi.single i (1 : ℚ) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = H (∑ i, x i • Pi.single i (1 : ℚ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    _ = H x := congrArg H h

theorem eval_operate (H : Op n) (x : D.obj (n + 1)) :
    D.eval n (D.operate H x) = D.dual.operate H (D.eval (n + 1) x) := by
  funext φ
  change φ (D.operate H x) = H (fun f => φ (D.map f x))
  simp only [operate, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  exact expand H (fun f => φ (D.map f x))

/-- The universal scalar homotopy restricts to the original coefficients. -/
theorem homotopy (x : D.obj (n + 1)) :
    D.operate (operator (n + 1)) (D.d (n + 1) x) =
      D.average (n + 1) x - x - D.d n (D.operate (operator n) x) := by
  apply D.eval_injective
  rw [map_sub, map_sub, eval_operate, eval_average, eval_d, eval_d, eval_operate]
  exact D.dual.homotopy _

theorem homotopy_zero (x : D.obj 0) :
    D.average 0 x = D.operate (operator 0) (D.d 0 x) + x := by
  have hx : x ∈ D.alternating 0 := by
    change D.eval 0 x ∈ D.dual.branches.alternating 0
    rw [Branches.alternating_eq_top _ (by decide)]
    exact Submodule.mem_top
  rw [D.average_fixed hx]
  simp [operate, operator]

theorem homotopy_succ (x : D.obj (n + 1)) :
    D.average (n + 1) x = D.operate (operator (n + 1)) (D.d (n + 1) x) +
      D.d n (D.operate (operator n) x) + x := by
  rw [homotopy, sub_add_cancel, sub_add_cancel]

/-- A homotopy written in the adjacent degrees of a nonnegative cochain complex. -/
def cochainHomotopy {C : Type u} [Category.{v} C] [Preadditive C]
    {K L : CochainComplex C ℕ} (f g : K ⟶ L)
    (H : ∀ n, K.X (n + 1) ⟶ L.X n)
    (h₀ : f.f 0 = K.d 0 1 ≫ H 0 + g.f 0)
    (hs : ∀ n, f.f (n + 1) =
      K.d (n + 1) (n + 2) ≫ H (n + 1) + H n ≫ L.d n (n + 1) + g.f (n + 1)) :
    Homotopy f g where
  hom i j := if h : j + 1 = i then eqToHom (congrArg K.X h.symm) ≫ H j else 0
  zero i j h := dite_eq_right h
  comm i := by
    rw [Homotopy.dNext_cochainComplex]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero]
      simpa using h₀
    | succ i =>
      rw [Homotopy.prevD_succ_cochainComplex]
      simpa using hs i

/-- The ordinary complex of all coefficient vectors. -/
abbrev ordinary : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of D.obj (fun n => ModuleCat.ofHom (D.d n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (D.d_sq n)))

@[simp] theorem ordinary_d (n : ℕ) :
    D.ordinary.d n (n + 1) = ModuleCat.ofHom (D.d n) :=
  CochainComplex.of_d D.obj (fun i => ModuleCat.ofHom (D.d i)) n

/-- Restrict the same differential to the sign subspaces. -/
def coboundary (n : ℕ) : D.alternating n →ₗ[ℚ] D.alternating (n + 1) :=
  (D.d n).restrict fun _ hx => D.d_mem hx

abbrev cochains : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (D.alternating n))
    (fun n => ModuleCat.ofHom (D.coboundary n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (D.d_sq n x.val)))

@[simp] theorem cochains_d (n : ℕ) :
    D.cochains.d n (n + 1) = ModuleCat.ofHom (D.coboundary n) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℚ (D.alternating i))
    (fun i => ModuleCat.ofHom (D.coboundary i)) n

def inclusion : D.cochains ⟶ D.ordinary :=
  HomologicalComplex.Hom.mk (fun n => ModuleCat.ofHom (D.alternating n).subtype) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    rw [cochains_d, ordinary_d]
    rfl)

/-- Normalized signed projection onto the alternating complex. -/
def projection : D.ordinary ⟶ D.cochains :=
  HomologicalComplex.Hom.mk (fun n => ModuleCat.ofHom
    ((D.average n).codRestrict _ fun x => D.average_mem x)) (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [cochains_d, ordinary_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (D.average_d x).symm))

@[simp] theorem inclusion_projection : D.inclusion ≫ D.projection = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (D.average_fixed x.property))

theorem projection_inclusion (x : D.obj n) :
    D.inclusion.f n (D.projection.f n x) = D.average n x := rfl

/-- Signed projection is cochain homotopic to the identity, including the augmentation. -/
def averageHomotopy : Homotopy (D.projection ≫ D.inclusion) (𝟙 _) :=
  cochainHomotopy _ _ (fun n => ModuleCat.ofHom (D.operate (operator n))) (by
    rw [ordinary_d]
    exact ModuleCat.hom_ext (LinearMap.ext D.homotopy_zero)) (by
    intro n
    rw [ordinary_d, ordinary_d]
    exact ModuleCat.hom_ext (LinearMap.ext D.homotopy_succ))

def signedHomotopyEquiv : HomotopyEquiv D.cochains D.ordinary where
  hom := D.inclusion
  inv := D.projection
  homotopyHomInvId := Homotopy.ofEq D.inclusion_projection
  homotopyInvHomId := D.averageHomotopy

/-- The inclusion gives a canonical isomorphism on cohomology. -/
def signedIso (n : ℕ) : D.cochains.homology n ≅ D.ordinary.homology n :=
  D.signedHomotopyEquiv.toHomologyIso n

theorem quasiIso_inclusion : QuasiIso D.inclusion where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (D.signedIso n).isIso_hom

end CoefficientDiagram

end StackMHS.Boundary
