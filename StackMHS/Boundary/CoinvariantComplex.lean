module

public import StackMHS.Boundary.FiniteAveraging
public import StackMHS.Boundary.DualComplex

/-!
# Rational coinvariants of a complex with finite group action

We divide an actual chain complex by the span of the differences of a
chain and its translates. The differential descends, and averaging gives
a chain section. Consequently the homology of the quotient is the
coinvariant quotient of the homology. On the dual complexes pullback
identifies quotient cohomology with the invariant classes.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Representation

universe u

namespace StackMHS.Boundary.GroupComplex

variable {ι : Type*} {c : ComplexShape ι} {G : Type*} [Group G]
  {K : HomologicalComplex (ModuleCat.{u} ℚ) c} (a : G →* CategoryTheory.End K)

/-- The representation on chains in a fixed degree. -/
def term (i : ι) : Representation ℚ G (K.X i) where
  toFun g := ((a g).asHom.f i).hom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem comm (i j : ι) (g : G) (x : K.X i) :
    K.d i j (term a i g x) = term a j g (K.d i j x) := by
  change K.d i j ((a g).asHom.f i x) = (a g).asHom.f j (K.d i j x)
  rw [← ModuleCat.comp_apply, (a g).asHom.comm]
  rfl

/-- The differential on termwise coinvariants. -/
def differential (i j : ι) :
    (term a i).Coinvariants →ₗ[ℚ] (term a j).Coinvariants :=
  Coinvariants.lift (term a i) ((Coinvariants.mk (term a j)).comp (K.d i j).hom) (by
    intro g
    apply LinearMap.ext
    intro x
    change Coinvariants.mk _ (K.d i j (term a i g x)) = Coinvariants.mk _ (K.d i j x)
    rw [comm, Coinvariants.mk_self_apply])

@[simp] theorem differential_mk (i j : ι) (x : K.X i) :
    differential a i j (Coinvariants.mk _ x) = Coinvariants.mk _ (K.d i j x) := rfl

/-- The complex of coinvariants. -/
abbrev quotient : HomologicalComplex (ModuleCat.{u} ℚ) c where
  X i := ModuleCat.of ℚ (term a i).Coinvariants
  d i j := ModuleCat.ofHom (differential a i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (term a i) z
    change Coinvariants.mk _ (K.d i j x) = 0
    rw [K.shape i j h]
    exact map_zero _
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (term a i) z
    change Coinvariants.mk _ (K.d j k (K.d i j x)) = 0
    rw [← ModuleCat.comp_apply, K.d_comp_d]
    exact map_zero _

/-- Projection of complexes. -/
def projection : K ⟶ quotient a where
  f i := ModuleCat.ofHom (Coinvariants.mk (term a i))
  comm' _ _ _ := rfl

@[reassoc] theorem act_projection (g : G) : (a g).asHom ≫ projection a = projection a := by
  apply HomologicalComplex.hom_ext
  intro i
  exact ModuleCat.hom_ext (LinearMap.ext (Coinvariants.mk_self_apply (term a i) g))

theorem finite_quotient (i : ι) [FiniteDimensional ℚ (K.X i)] :
    FiniteDimensional ℚ ((quotient a).X i) :=
  inferInstanceAs (FiniteDimensional ℚ (term a i).Coinvariants)

variable [Finite G]

/-- Splitting by the canonical invariant representatives. -/
def split : quotient a ⟶ K where
  f i := ModuleCat.ofHom (averageSection (term a i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (term a i) z
    exact rationalAverage_natural (term a i) (term a j) (K.d i j).hom (comm a i j) x

@[simp, reassoc] theorem split_projection : split a ≫ projection a = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  exact ModuleCat.hom_ext (LinearMap.ext (mk_averageSection (term a i)))

theorem projection_split_apply (i : ι) (x : K.X i) :
    (projection a ≫ split a).f i x = rationalAverage (term a i) x := rfl

/-- The induced representation on homology, via the actual homology maps. -/
def homology (i : ι) : Representation ℚ G (K.homology i) where
  toFun g := (homologyMap (a g).asHom i).hom
  map_one' := by rw [map_one, CategoryTheory.End.one_asHom, homologyMap_id]; rfl
  map_mul' g h := by
    rw [map_mul, CategoryTheory.End.mul_asHom, homologyMap_comp]
    rfl

/-- Averaging commutes with forming homology. -/
theorem homology_average (i : ι) (x : K.homology i) :
    homologyMap (projection a ≫ split a) i x = rationalAverage (homology a i) x := by
  let := Fintype.ofFinite G
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  have h : cyclesMap (projection a ≫ split a) i z =
      (Fintype.card G : ℚ)⁻¹ • ∑ g, cyclesMap (a g).asHom i z := by
    apply iCycles_injective
    rw [cyclesMap_apply, projection_split_apply, rationalAverage_apply, map_smul, map_sum]
    simp only [cyclesMap_apply]
    rfl
  rw [homologyMap_on_cycle, h, map_smul, map_sum, rationalAverage_apply]
  simp only [← homologyMap_on_cycle]
  rfl

omit [Finite G] in
theorem projection_homology_invariant (i : ι) (g : G) (x : K.homology i) :
    homologyMap (projection a) i (homology a i g x) = homologyMap (projection a) i x := by
  change homologyMap (projection a) i (homologyMap (a g).asHom i x) = _
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, act_projection]

/-- The map induced on homology factors through the coinvariants. -/
def descendHomology (i : ι) :
    (homology a i).Coinvariants →ₗ[ℚ] (quotient a).homology i :=
  Coinvariants.lift (homology a i) (homologyMap (projection a) i).hom
    (fun g => LinearMap.ext (projection_homology_invariant a i g))

/-- Projection identifies the coinvariants of homology with homology
of the termwise quotient. -/
def homologyEquiv (i : ι) : (homology a i).Coinvariants ≃ₗ[ℚ] (quotient a).homology i :=
  LinearEquiv.ofLinearMap (descendHomology a i)
    ((Coinvariants.mk (homology a i)).comp (homologyMap (split a) i).hom)
    (by
      apply LinearMap.ext
      intro x
      change homologyMap (projection a) i (homologyMap (split a) i x) = x
      rw [← ModuleCat.comp_apply, ← homologyMap_comp, split_projection, homologyMap_id]
      rfl)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (homology a i) y
      change Coinvariants.mk _ (homologyMap (split a) i (homologyMap (projection a) i x)) =
        Coinvariants.mk (homology a i) x
      rw [← ModuleCat.comp_apply, ← homologyMap_comp, homology_average, rationalAverage_mk])

@[simp] theorem homologyEquiv_mk (i : ι) (x : K.homology i) :
    homologyEquiv a i (Coinvariants.mk _ x) = homologyMap (projection a) i x := rfl

/-- The action on cohomology is contravariant, hence uses inverses. -/
def cohomology (i : ι) : Representation ℚ G ((dualComplex K).homology i) where
  toFun g := (homologyMap (dualComplexMap (a g⁻¹).asHom) i).hom
  map_one' := by
    rw [inv_one, map_one, CategoryTheory.End.one_asHom, dualComplexMap_id, homologyMap_id]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, CategoryTheory.End.mul_asHom, dualComplexMap_comp, homologyMap_comp]
    rfl

omit [Finite G] in
theorem mem_invariants (i : ι) (x : (dualComplex K).homology i) :
    x ∈ (cohomology a i).invariants ↔
      ∀ g, homologyMap (dualComplexMap (a g).asHom) i x = x := by
  constructor
  · intro h g
    have he : homologyMap (dualComplexMap (a (g⁻¹)⁻¹).asHom) i x = x := h g⁻¹
    rwa [inv_inv] at he
  · exact fun h g => h g⁻¹

omit [Finite G] in
theorem projection_pull_fixed (i : ι) (z : (dualComplex (quotient a)).homology i) :
    homologyMap (dualComplexMap (projection a)) i z ∈ (cohomology a i).invariants := by
  rw [mem_invariants]
  intro g
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← dualComplexMap_comp, act_projection]

theorem split_pull_projection_pull (i : ι) (z : (dualComplex (quotient a)).homology i) :
    homologyMap (dualComplexMap (split a)) i
      (homologyMap (dualComplexMap (projection a)) i z) = z := by
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← dualComplexMap_comp,
    split_projection, dualComplexMap_id, homologyMap_id]
  rfl

/-- A fixed cohomology class descends by pulling back along the averaging
section. The proof evaluates on homology, so no choice of invariant
cocycle representative is required. -/
theorem projection_pull_split_pull (i : ι) (z : (dualComplex K).homology i)
    (hz : z ∈ (cohomology a i).invariants) :
    homologyMap (dualComplexMap (projection a)) i
      (homologyMap (dualComplexMap (split a)) i z) = z := by
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← dualComplexMap_comp]
  apply (cohomologyDualEquiv K i).injective
  apply LinearMap.ext
  intro x
  change homologyToDual K i x
    (homologyMap (dualComplexMap (projection a ≫ split a)) i z) = homologyToDual K i x z
  rw [← homologyToDual_natural_apply, homology_average]
  apply rationalAverage_eval (homology a i) (cohomologyToDual K i z)
  intro g y
  change homologyToDual K i (homologyMap (a g).asHom i y) z = homologyToDual K i y z
  rw [homologyToDual_natural_apply, (mem_invariants a i z).mp hz]

/-- Cohomology of the dual of the coinvariant complex is precisely the
invariant subspace of cohomology. -/
def cohomologyEquiv (i : ι) :
    (dualComplex (quotient a)).homology i ≃ₗ[ℚ] (cohomology a i).invariants :=
  LinearEquiv.ofLinearMap
    ((homologyMap (dualComplexMap (projection a)) i).hom.codRestrict _
      (projection_pull_fixed a i))
    ((homologyMap (dualComplexMap (split a)) i).hom.comp (cohomology a i).invariants.subtype)
    (LinearMap.ext fun z => Subtype.ext (projection_pull_split_pull a i z.val z.property))
    (LinearMap.ext (split_pull_projection_pull a i))

@[simp] theorem cohomologyEquiv_apply (i : ι) (z : (dualComplex (quotient a)).homology i) :
    (cohomologyEquiv a i z).val = homologyMap (dualComplexMap (projection a)) i z := rfl

end StackMHS.Boundary.GroupComplex
