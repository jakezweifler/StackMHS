module

public import StackMHS.Hodge.Rigid

/-!
# Rational Hodge classes and morphisms

For a rational mixed Hodge structure M, its rational Hodge classes are the
rational vectors in W₀ whose complexifications lie in F⁰. They correspond
to morphisms ℚ(0) → M by evaluation on 1. Applying this to M∨ ⊗ N identifies
its Hodge classes with rational Hodge morphisms M → N under the ordinary
tensor-Hom equivalence, including when the universes of M and N differ.

Compare Deligne, *Théorie de Hodge II*, §2.3 for the tensor operations
on mixed Hodge structures.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace StackMHS.MHS

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V}

/-- Rational Hodge classes in a mixed Hodge structure. -/
def hodgeClasses (M : MHS U) : Submodule ℚ U :=
  M.W 0 ⊓ ((M.F 0).restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ U 1)

theorem mem_hodgeClasses {x : U} :
    x ∈ M.hodgeClasses ↔ x ∈ M.W 0 ∧ (1 : ℂ) ⊗ₜ[ℚ] x ∈ M.F 0 := Iff.rfl

/-- Rationality puts a Hodge class in the conjugate step as well. -/
theorem mem_G_of_mem_hodgeClasses {x : U} (hx : x ∈ M.hodgeClasses) :
    (1 : ℂ) ⊗ₜ[ℚ] x ∈ M.G 0 := by
  rw [G, mem_conjSub, conjC_tmul, map_one]
  exact (mem_hodgeClasses.mp hx).2

/-- A morphism out of ℚ(0) gives a Hodge class by evaluation on 1. -/
theorem Hom.one_mem_hodgeClasses (f : Hom (tate 0) M) : f 1 ∈ M.hodgeClasses :=
  mem_hodgeClasses.mpr
    ⟨f.mapW 0 ⟨1, by simp, rfl⟩, f.mapF 0 ⟨1 ⊗ₜ[ℚ] (1 : ℚ), by simp, rfl⟩⟩

/-- The morphism sending 1 to a given rational Hodge class. -/
def Hom.ofHodgeClass (x : M.hodgeClasses) : Hom (tate 0) M where
  toLinearMap := LinearMap.id.smulRight (x : U)
  mapW n := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases hn : 0 ≤ n
    · exact (M.W n).smul_mem a (M.monoW hn x.property.1)
    · simp [hn] at ha
      simp [ha]
  mapF p := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hp : p ≤ 0
    · have h : (1 : ℂ) ⊗ₜ[ℚ] (x : U) ∈ M.F p := M.antiF hp x.property.2
      clear hy
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add]; exact (M.F p).add_mem hy hz
      | tmul a q =>
        change a ⊗ₜ[ℚ] (q • (x : U)) ∈ M.F p
        rw [TensorProduct.tmul_smul]
        apply (M.F p).smul_of_tower_mem
        simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using (M.F p).smul_mem a h
    · simp [hp] at hy
      simp [hy]

@[simp] theorem Hom.ofHodgeClass_apply (x : M.hodgeClasses) (q : ℚ) :
    ofHodgeClass x q = q • (x : U) := rfl

/-- Morphisms from ℚ(0) classify rational Hodge classes. -/
def tateHomEquivHodgeClasses (M : MHS U) : Hom (tate 0) M ≃ₗ[ℚ] M.hodgeClasses where
  toFun f := ⟨f 1, f.one_mem_hodgeClasses⟩
  invFun x := Hom.ofHodgeClass x
  left_inv f := Hom.ext (LinearMap.ext_ring (one_smul ℚ (f 1)))
  right_inv x := Subtype.ext (one_smul ℚ (x : U))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The image of a Hodge class under a morphism is a Hodge class. -/
theorem Hom.map_hodgeClasses (f : Hom M N) : M.hodgeClasses.map f.toLinearMap ≤ N.hodgeClasses := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_hodgeClasses.mpr
    ⟨f.mapW 0 ⟨x, hx.1, rfl⟩, f.mapF 0 ⟨1 ⊗ₜ[ℚ] x, hx.2, rfl⟩⟩

/-- The tensor attached to an MHS morphism is a rational Hodge class, since
coevaluation and tensoring with a morphism preserve the filtrations. -/
def Hom.homClass (f : Hom M N) : (M.dual.tensor N).hodgeClasses :=
  tateHomEquivHodgeClasses _
    ((Hom.tensorComm N M.dual).comp ((f.tensor (Hom.id M.dual)).comp M.coevaluation))

/-- The Hodge class of f corresponds to its usual rational linear map. -/
theorem Hom.dualTensorHom_homClass (f : Hom M N) :
    dualTensorHom ℚ U V (f.homClass : Dual ℚ U ⊗[ℚ] V) = f.toLinearMap := by
  apply LinearMap.ext
  intro x
  have aux (t : U ⊗[ℚ] Dual ℚ U) :
      dualTensorHom ℚ U V
        (Hom.tensorComm N M.dual ((f.tensor (Hom.id M.dual)) t)) x =
        f (M.tensorEvalRight M (t ⊗ₜ[ℚ] x)) := by
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ht, ht']
    | tmul u φ => exact (map_smul f.toLinearMap (φ x) u).symm
  have hx : M.tensorEvalRight M (M.coevaluation 1 ⊗ₜ[ℚ] x) = x :=
    congrArg (fun g : Hom M M => g x) M.coevaluation_evaluation
  exact (aux (M.coevaluation 1)).trans (congrArg f.toLinearMap hx)

/-- Contract a Hodge class in M∨ ⊗ N with a vector of M. -/
def Hom.ofTensorClass (t : (M.dual.tensor N).hodgeClasses) : Hom M N :=
  (N.tensorEvalRight M).comp
    ((((Hom.tensorComm M.dual N).comp (Hom.ofHodgeClass t)).tensor (Hom.id M)).comp
      (Hom.tensorUnitLeftInv M))

theorem Hom.ofTensorClass_toLinearMap (t : (M.dual.tensor N).hodgeClasses) :
    (Hom.ofTensorClass t).toLinearMap = dualTensorHom ℚ U V (t : Dual ℚ U ⊗[ℚ] V) := by
  apply LinearMap.ext
  intro x
  have aux (z : Dual ℚ U ⊗[ℚ] V) :
      N.tensorEvalRight M (Hom.tensorComm M.dual N z ⊗ₜ[ℚ] x) =
        dualTensorHom ℚ U V z x := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hz, hz']
    | tmul φ v => rfl
  change N.tensorEvalRight M (Hom.tensorComm M.dual N ((1 : ℚ) • t.val) ⊗ₜ[ℚ] x) = _
  rw [one_smul]
  exact aux t.val

/-- The vector representing f under the ordinary tensor-Hom isomorphism. -/
theorem Hom.homClass_val (f : Hom M N) :
    (f.homClass : Dual ℚ U ⊗[ℚ] V) = (dualTensorHomEquiv ℚ U V).symm f.toLinearMap := by
  rw [← f.dualTensorHom_homClass, dualTensorHomEquiv_symm_dualTensorHom]

/-- Rational Hodge morphisms are exactly the rational Hodge classes of the
internal Hom. The underlying tensor is the usual one for vector spaces. -/
def homEquivHodgeClasses (M : MHS U) (N : MHS V) :
    Hom M N ≃ₗ[ℚ] (M.dual.tensor N).hodgeClasses where
  toFun f := f.homClass
  invFun t := Hom.ofTensorClass t
  left_inv f := Hom.ext ((Hom.ofTensorClass_toLinearMap _).trans f.dualTensorHom_homClass)
  right_inv t := by
    apply Subtype.ext
    rw [Hom.homClass_val, Hom.ofTensorClass_toLinearMap, dualTensorHomEquiv_symm_dualTensorHom]
  map_add' f g := by
    apply Subtype.ext
    rw [Submodule.coe_add, Hom.homClass_val, Hom.homClass_val, Hom.homClass_val,
      Hom.add_toLinearMap, map_add]
  map_smul' q f := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Hom.homClass_val, Hom.homClass_val,
      Hom.smul_toLinearMap, map_smul]
    rfl

/-- An arbitrary rational linear map respects W and F exactly when its
usual tensor is rational of Hodge class (0,0). -/
theorem hom_iff_mem_hodgeClasses (M : MHS U) (N : MHS V) (f : U →ₗ[ℚ] V) :
    (∃ g : Hom M N, g.toLinearMap = f) ↔
      (dualTensorHomEquiv ℚ U V).symm f ∈ (M.dual.tensor N).hodgeClasses := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← g.homClass_val]
    exact g.homClass.property
  · intro h
    refine ⟨Hom.ofTensorClass ⟨_, h⟩, ?_⟩
    rw [Hom.ofTensorClass_toLinearMap]
    exact dualTensorHom_dualTensorHomEquiv_symm _

/-- A class of type (m,m) on M is an ordinary Hodge class on M(m). -/
theorem mem_hodgeClasses_twist {m : ℤ} {x : U} :
    x ∈ (M.twist m).hodgeClasses ↔
      x ∈ M.W (2 * m) ∧ (1 : ℂ) ⊗ₜ[ℚ] x ∈ M.F m := by
  rw [mem_hodgeClasses, twist_W, twist_F, zero_add, zero_add]

/-- A pure structure of nonzero weight has no nonzero rational Hodge class. -/
theorem IsPure.hodgeClasses_eq_bot {w : ℤ} (hM : M.IsPure w) (hw : w ≠ 0) :
    M.hodgeClasses = ⊥ := by
  apply bot_unique
  intro x hx
  let f := Hom.ofHodgeClass (M := M) ⟨x, hx⟩
  have h : f.toLinearMap = 0 :=
    f.eq_zero_of_pure (isPure_tate 0) hM (by omega)
  change x = 0
  have h1 : (1 : ℚ) • x = 0 := DFunLike.congr_fun h 1
  rwa [one_smul] at h1

@[simp] theorem hodgeClasses_tate_zero : (tate 0).hodgeClasses = ⊤ := by
  apply top_unique
  intro x _
  simp [mem_hodgeClasses]

/-- Only the untwisted Tate line has a nonzero rational Hodge class. -/
theorem hodgeClasses_tate (m : ℤ) :
    (tate m).hodgeClasses = if m = 0 then ⊤ else ⊥ := by
  split
  · subst m
    exact hodgeClasses_tate_zero
  · exact (isPure_tate m).hodgeClasses_eq_bot (by omega)

end StackMHS.MHS

namespace StackMHS.MHSCat

open CategoryTheory

/-- In the bundled category this is the Hodge class description of the Hom
space in terms of the internal Hom supplied by the closed structure. -/
def homEquivHodgeClasses (X Y : MHSCat) :
    (X ⟶ Y) ≃ₗ[ℚ] ((ihom X).obj Y).str.hodgeClasses :=
  MHS.homEquivHodgeClasses X.str Y.str

end StackMHS.MHSCat
