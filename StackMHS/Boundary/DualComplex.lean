module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Evaluation between rational chains and cochains

A cocycle on a rational complex induces a functional on homology by evaluation.
All functionals arise this way by extension from cycles, and the kernel consists
of coboundaries. Thus dual-complex cohomology is the linear dual of homology,
with no finiteness condition. In the opposite direction, finite dimension in the
degree under consideration suffices to make evaluation an isomorphism.

The dual differential is transposition, with no shift or extra sign. The degree
shift for an augmented boundary complex is handled separately.
-/

@[expose] public noncomputable section

open Module CategoryTheory

universe u

namespace StackMHS.Boundary

variable {ι : Type*} {c : ComplexShape ι}
  {K L P : HomologicalComplex (ModuleCat.{u} ℚ) c}

/-- The rational dual complex. In the case of chains this is a cochain complex. -/
abbrev dualComplex (K : HomologicalComplex (ModuleCat.{u} ℚ) c) :
    HomologicalComplex (ModuleCat.{u} ℚ) c.symm where
  X i := ModuleCat.of ℚ (Dual ℚ (K.X i))
  d i j := ModuleCat.ofHom (K.d j i).hom.dualMap
  shape i j hij := by
    rw [K.shape j i hij]
    ext
    simp
  d_comp_d' i j k _ _ := by
    ext φ x
    change φ (K.d j i (K.d k j x)) = 0
    rw [← ModuleCat.comp_apply, K.d_comp_d]
    simp

@[simp] theorem dualComplex_d (K : HomologicalComplex (ModuleCat.{u} ℚ) c) (i j : ι)
    (φ : Dual ℚ (K.X i)) (x : K.X j) :
    (dualComplex K).d i j φ x = φ (K.d j i x) := rfl

/-- Pullback of cochains along a chain map. -/
def dualComplexMap (f : K ⟶ L) : dualComplex L ⟶ dualComplex K where
  f i := ModuleCat.ofHom (f.f i).hom.dualMap
  comm' i j _ := by
    ext φ x
    change φ (f.f i (K.d j i x)) = φ (L.d j i (f.f j x))
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]

@[simp] theorem dualComplexMap_apply (f : K ⟶ L) (i : ι) (φ : Dual ℚ (L.X i)) (x : K.X i) :
    (dualComplexMap f).f i φ x = φ (f.f i x) := rfl

@[simp] theorem dualComplexMap_id (K : HomologicalComplex (ModuleCat.{u} ℚ) c) :
    dualComplexMap (𝟙 K) = 𝟙 (dualComplex K) := by ext; rfl

@[simp] theorem dualComplexMap_comp (f : K ⟶ L) (g : L ⟶ P) :
    dualComplexMap (f ≫ g) = dualComplexMap g ≫ dualComplexMap f := by ext; rfl

section Cycles

variable (K) (i : ι)

theorem cycle_d (j : ι) (x : K.cycles i) : K.d i j (K.iCycles i x) = 0 := by
  rw [← ModuleCat.comp_apply, K.iCycles_d]
  rfl

/-- A vector in the kernel of the outgoing differential is a cycle. -/
theorem exists_cycle (x : K.X i) (hx : K.d i (c.next i) x = 0) :
    ∃ z : K.cycles i, K.iCycles i z = x := by
  let S := K.sc i
  let z : S.moduleCatLeftHomologyData.K := ⟨x, hx⟩
  exact ⟨S.moduleCatCyclesIso.inv z, S.moduleCatCyclesIso_inv_iCycles_apply z⟩

theorem homologyπ_surjective : Function.Surjective (K.homologyπ i).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem iCycles_injective : Function.Injective (K.iCycles i).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

/-- The canonical homology projection kills precisely the boundaries. -/
theorem homologyπ_eq_zero_iff (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ K.iCycles i z ∈ LinearMap.range (K.d (c.prev i) i).hom := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
  rw [← hi.eq_iff, map_zero, ← ModuleCat.comp_apply, HomologicalComplex.homology_π_ι,
    ModuleCat.comp_apply]
  exact (K.sc i).moduleCat_pOpcycles_eq_zero_iff _

/-- Local finiteness of the chain group suffices to make homology finite-dimensional. -/
theorem finiteDimensional_homology [FiniteDimensional ℚ (K.X i)] :
    FiniteDimensional ℚ (K.homology i) := by
  let : FiniteDimensional ℚ (K.cycles i) :=
    FiniteDimensional.of_injective _ (iCycles_injective K i)
  exact FiniteDimensional.of_surjective _ (homologyπ_surjective K i)

end Cycles

section Evaluation

variable (K) (i : ι)

/-- A cocycle vanishes on boundaries. -/
theorem cocycle_boundary (z : (dualComplex K).cycles i) (j : ι) (x : K.X j) :
    (dualComplex K).iCycles i z (K.d j i x) = 0 :=
  DFunLike.congr_fun (cycle_d (dualComplex K) i j z) x

/-- The functional on homology represented by a cocycle. -/
def cycleFunctional (z : (dualComplex K).cycles i) : Dual ℚ (K.homology i) :=
  LinearMap.liftOfSurjective (homologyπ_surjective K i)
    ⟨((dualComplex K).iCycles i z).comp (K.iCycles i).hom, by
      intro x hx
      obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff K i x).mp hx
      change (dualComplex K).iCycles i z (K.iCycles i x) = 0
      rw [← hy]
      exact cocycle_boundary K i z _ y⟩

theorem cycleFunctional_apply (z : (dualComplex K).cycles i) (x : K.cycles i) :
    cycleFunctional K i z (K.homologyπ i x) = (dualComplex K).iCycles i z (K.iCycles i x) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Evaluation of a cocycle on homology. -/
def cocycleToDual : (dualComplex K).cycles i →ₗ[ℚ] Dual ℚ (K.homology i) where
  toFun := cycleFunctional K i
  map_add' z w := by
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := homologyπ_surjective K i a
    simp only [LinearMap.add_apply, cycleFunctional_apply, map_add]
  map_smul' a z := by
    apply LinearMap.ext
    intro b
    obtain ⟨x, rfl⟩ := homologyπ_surjective K i b
    simp only [RingHom.id_apply, LinearMap.smul_apply, cycleFunctional_apply, map_smul]

@[simp] theorem cocycleToDual_apply (z : (dualComplex K).cycles i) (x : K.cycles i) :
    cocycleToDual K i z (K.homologyπ i x) = (dualComplex K).iCycles i z (K.iCycles i x) :=
  cycleFunctional_apply K i z x

/-- A cocycle vanishes on homology precisely when it is a coboundary.
The annihilator of the kernel of the outgoing differential is the image
of its transpose. -/
theorem cocycleToDual_eq_zero_iff (z : (dualComplex K).cycles i) :
    cocycleToDual K i z = 0 ↔ (dualComplex K).homologyπ i z = 0 := by
  rw [homologyπ_eq_zero_iff]
  change _ ↔ (dualComplex K).iCycles i z ∈ (K.d i (c.next i)).hom.dualMap.range
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro hz x hx
    obtain ⟨x, rfl⟩ := exists_cycle K i x hx
    rw [← cocycleToDual_apply, hz, LinearMap.zero_apply]
  · intro hz
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := homologyπ_surjective K i a
    exact (cocycleToDual_apply K i z x).trans (hz _ (cycle_d K i _ x))

/-- Every functional on homology is represented by a cocycle.
Extend its pullback from cycles to the entire chain group. -/
theorem cocycleToDual_surjective : Function.Surjective (cocycleToDual K i) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective (iCycles_injective K i)
    (φ.comp (K.homologyπ i).hom)
  have hψ' (x : K.cycles i) : ψ (K.iCycles i x) = φ (K.homologyπ i x) :=
    DFunLike.congr_fun hψ x
  have h : (dualComplex K).d i (c.symm.next i) ψ = 0 := by
    apply LinearMap.ext
    intro y
    change K.X (c.prev i) at y
    change ψ (K.d (c.prev i) i y) = 0
    have hy : K.iCycles i (K.toCycles (c.prev i) i y) = K.d (c.prev i) i y := by
      rw [← ModuleCat.comp_apply, K.toCycles_i]
    rw [← hy, hψ', ← ModuleCat.comp_apply, K.toCycles_comp_homologyπ]
    exact map_zero φ
  obtain ⟨z, hz⟩ := exists_cycle (dualComplex K) i ψ h
  refine ⟨z, LinearMap.ext fun a => ?_⟩
  obtain ⟨x, rfl⟩ := homologyπ_surjective K i a
  exact (cocycleToDual_apply K i z x).trans ((DFunLike.congr_fun hz _).trans (hψ' x))

/-- Descent of evaluation to cohomology of the dual complex. -/
def cohomologyToDual : (dualComplex K).homology i →ₗ[ℚ] Dual ℚ (K.homology i) :=
  LinearMap.liftOfSurjective (homologyπ_surjective (dualComplex K) i)
    ⟨cocycleToDual K i, fun z hz => (cocycleToDual_eq_zero_iff K i z).mpr hz⟩

@[simp] theorem cohomologyToDual_π (z : (dualComplex K).cycles i) :
    cohomologyToDual K i ((dualComplex K).homologyπ i z) = cocycleToDual K i z :=
  LinearMap.equivOfSurjective_apply _ _

theorem cohomologyToDual_bijective : Function.Bijective (cohomologyToDual K i) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
    intro a ha
    obtain ⟨z, rfl⟩ := homologyπ_surjective (dualComplex K) i a
    apply (Submodule.mem_bot _).mpr
    exact (cocycleToDual_eq_zero_iff K i z).mp ((cohomologyToDual_π K i z).symm.trans ha)
  · intro φ
    obtain ⟨z, rfl⟩ := cocycleToDual_surjective K i φ
    exact ⟨_, cohomologyToDual_π K i z⟩

/-- Cohomology of rational dual cochains coincides with the full dual of homology. -/
def cohomologyDualEquiv : (dualComplex K).homology i ≃ₗ[ℚ] Dual ℚ (K.homology i) :=
  LinearEquiv.ofBijective _ (cohomologyToDual_bijective K i)

@[simp] theorem cohomologyDualEquiv_apply (z : (dualComplex K).cycles i) (x : K.cycles i) :
    cohomologyDualEquiv K i ((dualComplex K).homologyπ i z) (K.homologyπ i x) =
      (dualComplex K).iCycles i z (K.iCycles i x) := by
  change cohomologyToDual K i _ _ = _
  rw [cohomologyToDual_π, cocycleToDual_apply]

/-- The Kronecker pairing, with homology in the first argument. -/
def homologyToDual : K.homology i →ₗ[ℚ] Dual ℚ ((dualComplex K).homology i) :=
  (cohomologyToDual K i).flip

@[simp] theorem homologyToDual_apply (x : K.cycles i) (z : (dualComplex K).cycles i) :
    homologyToDual K i (K.homologyπ i x) ((dualComplex K).homologyπ i z) =
      (dualComplex K).iCycles i z (K.iCycles i x) :=
  cohomologyDualEquiv_apply K i z x

/-- Finite-dimensional homology suffices for perfection of the Kronecker pairing. -/
theorem homologyToDual_isPerfPair [FiniteDimensional ℚ (K.homology i)] :
    (homologyToDual K i).IsPerfPair :=
  (LinearMap.IsPerfPair.of_bijective _ (cohomologyToDual_bijective K i)).flip

/-- Evaluation identifies homology with the dual of cohomology for a complex
whose group in degree `i` is finite-dimensional. -/
def homologyDualEquiv [FiniteDimensional ℚ (K.X i)] :
    K.homology i ≃ₗ[ℚ] Dual ℚ ((dualComplex K).homology i) := by
  let : FiniteDimensional ℚ (K.homology i) := finiteDimensional_homology K i
  exact LinearEquiv.ofBijective _ (homologyToDual_isPerfPair K i).bijective_left

@[simp] theorem homologyDualEquiv_apply [FiniteDimensional ℚ (K.X i)]
    (x : K.cycles i) (z : (dualComplex K).cycles i) :
    homologyDualEquiv K i (K.homologyπ i x) ((dualComplex K).homologyπ i z) =
      (dualComplex K).iCycles i z (K.iCycles i x) :=
  homologyToDual_apply K i x z

end Evaluation

section Naturality

open HomologicalComplex

variable (f : K ⟶ L) (i : ι)

theorem homologyMap_on_cycle (x : K.cycles i) :
    homologyMap f i (K.homologyπ i x) = L.homologyπ i (cyclesMap f i x) := by
  rw [← ModuleCat.comp_apply, homologyπ_naturality]
  rfl

theorem cyclesMap_apply (x : K.cycles i) :
    L.iCycles i (cyclesMap f i x) = f.f i (K.iCycles i x) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i]
  rfl

/-- The evaluation pairing is natural for arbitrary rational chain maps. -/
theorem homologyToDual_natural_apply (x : K.homology i) (z : (dualComplex L).homology i) :
    homologyToDual L i (homologyMap f i x) z =
      homologyToDual K i x (homologyMap (dualComplexMap f) i z) := by
  obtain ⟨x, rfl⟩ := homologyπ_surjective K i x
  obtain ⟨z, rfl⟩ := homologyπ_surjective (dualComplex L) i z
  simp only [homologyMap_on_cycle, homologyToDual_apply, cyclesMap_apply]
  exact (DFunLike.congr_fun (cyclesMap_apply (dualComplexMap f) i z) (K.iCycles i x)).symm

theorem homologyToDual_natural :
    (homologyToDual L i).comp (homologyMap f i).hom =
      (homologyMap (dualComplexMap f) i).hom.dualMap.comp (homologyToDual K i) :=
  LinearMap.ext fun x => LinearMap.ext (homologyToDual_natural_apply f i x)

theorem homologyDualEquiv_natural [FiniteDimensional ℚ (K.X i)] [FiniteDimensional ℚ (L.X i)] :
    (homologyDualEquiv L i).toLinearMap.comp (homologyMap f i).hom =
      (homologyMap (dualComplexMap f) i).hom.dualMap.comp (homologyDualEquiv K i).toLinearMap :=
  homologyToDual_natural f i

theorem cohomologyDualEquiv_natural :
    (cohomologyDualEquiv K i).toLinearMap.comp (homologyMap (dualComplexMap f) i).hom =
      (homologyMap f i).hom.dualMap.comp (cohomologyDualEquiv L i).toLinearMap :=
  LinearMap.ext fun z => LinearMap.ext fun x => (homologyToDual_natural_apply f i x z).symm

end Naturality

end StackMHS.Boundary
