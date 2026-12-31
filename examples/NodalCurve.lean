module

public import examples.PuncturedCurve

/-!
# Two punctures and a nonseparating node

Write ν : U → C for the normalization of the punctured nodal curve.
The two points E above the node belong to U. The two punctures D lie
in the compactification X and have already been removed from U.

We use only the geometric properties of this normalization square needed
by proper excision. These also apply to a more general pinching. The curve
C need not be smooth, so all Poincaré duality is applied on U.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Examples.NodalCurve

local notation "s" => RingHom.id ℂ

abbrev pointScheme := SFT.base (Sp ℂ)

variable {C U E : SchFT ℂ} (a : E ⟶ U) (v : pointScheme ⟶ C) (ν : U ⟶ C)

local instance (i : ℤ) : FiniteDimensional ℚ (cohom ℚ (points pointScheme) i) :=
  finiteCohom (Sp.pt s) i pointScheme

local instance (i : ℤ) : FiniteDimensional ℚ (relCohom ℚ (v.an (Sp.pt s)) i) :=
  finiteRelCohom (Sp.pt s) i v

/-- The relative projection H¹(C, {node}) → H¹(C) is an isomorphism.
Constants restrict surjectively to the node and a point has no H¹. -/
def forgetNode : MHSCat.of (relativeMHS s 1 v) ≅ MHSCat.of (schemeMHS s 1 C) := by
  let x : points pointScheme := SFT.basePt (Sp.pt s)
  have : PathConnectedSpace (points pointScheme) :=
    ⟨⟨x⟩, fun y z => by rw [Subsingleton.elim y z]⟩
  have onto : Function.Surjective (singularPull s 0 v).toLinearMap := by
    intro y
    refine ⟨constClass _ (value x y), ?_⟩
    exact (pullH_constClass ℚ (v.an (Sp.pt s)) _).trans (constClass_value x y)
  have hi : Function.Injective (relativeProjection s 1 v).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := ((relative_exact s 0 v rfl).2.2 y).mp hy
    obtain ⟨d, rfl⟩ := onto c
    exact (relative_exact s 0 v rfl).2.1.apply_apply_eq_zero d
  have := discrete_h1 (points pointScheme)
  have hs : Function.Surjective (relativeProjection s 1 v).toLinearMap :=
    fun y => ((relative_exact s 1 v rfl).1 y).mp (Subsingleton.elim _ _)
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (relativeProjection s 1 v)) ⟨hi, hs⟩
  exact asIso (MHSCat.ofHom (relativeProjection s 1 v))

variable [IsClosedImmersion a.hom] (exc : IsProperExcision v.hom ν.hom)
    (overNode : ν.hom ⁻¹' Set.range v.hom ⊆ Set.range a.hom)
    (square : E.toBase ≫ v = a ≫ ν)

/-- Away from v the square induces bijections on field-valued points.
Proper excision compares the two pairs. Forgetting the one-point boundary
on C gives the stated isomorphism. -/
def normalizationIso :
    MHSCat.of (H1 C) ≅ MHSCat.of (relativeMHS s 1 a) :=
  classicalIso s 1 C ≪≫ (forgetNode v).symm ≪≫
    relativeProperIso s 1 a v ν E.toBase exc overNode square

variable (branches : points E ≃ Fin 2)

include exc overNode square branches in
/-- The pullback along the actual normalization is surjective. -/
theorem pull_surjective : Function.Surjective (classicalPull s 1 ν).toLinearMap := by
  have : Finite (points E) := Finite.of_equiv _ branches.symm
  have := discrete_h1 (points E)
  have hq : Function.Surjective (relativeProjection s 1 a).toLinearMap :=
    fun y => ((relative_exact s 1 a rfl).1 y).mp (Subsingleton.elim _ _)
  have hp : Function.Surjective (relativePull s 1 a v ν E.toBase square).toLinearMap :=
    ((MHSCat.isIso_iff_bijective _).mp
      (relativeProper_isIso s 1 a v ν E.toBase square exc overNode)).surjective
  let e := Singular.cohomEquiv (TopCat.of (points U)) 1
  let d := Singular.cohomEquiv (TopCat.of (points C)) 1
  intro y
  obtain ⟨x, hx⟩ := hq (e y)
  obtain ⟨z, rfl⟩ := hp x
  have h := DFunLike.congr_fun
    (congrArg MHS.Hom.toLinearMap (relativeProjection_natural s 1 a v ν E.toBase square)) z
  refine ⟨d.symm (relativeProjection s 1 v z), e.injective ?_⟩
  rw [classicalPull_linear, Singular.cohomEquiv_natural]
  change pullH ℚ _ _ (d (d.symm _)) = e y
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm.trans hx

variable [PathConnectedSpace (points U)]

include exc overNode square branches in
/-- For a connected normalization each nonnegative step gains the same
line. It comes from the two values on E modulo the diagonal constants. -/
theorem step (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((H1 C).W k) = finrank ℚ ((H1 U).W k) + 1 := by
  have : Finite (points E) := Finite.of_equiv _ branches.symm
  have e := weight_rank_iso (normalizationIso a v ν exc overNode square) k
  change finrank ℚ ((H1 C).W k) = finrank ℚ ((relativeMHS s 1 a).W k) at e
  rw [e, finite_pair_rank a k hk, Nat.card_congr branches, Nat.card_fin, classical_rank]

include exc overNode square branches in
theorem positive_rank (k : ℤ) (hk : 0 < k) :
    multiplicity C k = multiplicity U k := by
  have e := graded_rank (H1 C) k
  rw [step a v ν exc overNode square branches _ (show 0 ≤ k - 1 by omega),
    step a v ν exc overNode square branches _ hk.le] at e
  have h := graded_rank (H1 U) k
  unfold multiplicity
  omega

/-- The positive grades are identified as Hodge structures by ν*. -/
def positiveIso (k : ℤ) (hk : 0 < k) :
    MHSCat.of ((H1 C).grWeight k) ≅ MHSCat.of ((H1 U).grWeight k) := by
  let f := classicalPull s 1 ν
  have surj : Function.Surjective (f.grWeightHom k).toLinearMap :=
    Filtered.graded_surjective f.isStrictW
      (pull_surjective a v ν exc overNode square branches) k
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (positive_rank a v ν exc overNode square branches k hk)).mpr surj
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (f.grWeightHom k)) ⟨inj, surj⟩
  exact asIso (MHSCat.ofHom (f.grWeightHom k))

variable {D X : SchFT ℂ} {b : D ⟶ X} {j : U ⟶ X}
    [Smooth X.π] [IsProjective X.π] (pair : SFT.TruePair b j) (dimX : ∀ x, X.π.rdim x = 1)

include exc overNode square branches pair in
/-- The kernel of normalization is precisely the graph contribution W₀. -/
theorem loop_kernel :
    LinearMap.ker (classicalPull s 1 ν).toLinearMap = (H1 C).W 0 := by
  have h₀ := PuncturedCurve.weight_zero pair
  have h₁ := step a v ν exc overNode square branches 0 le_rfl
  have h₂ := step a v ν exc overNode square branches 2 (by decide)
  let f := classicalPull s 1 ν
  have le : (H1 C).W 0 ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    exact (Submodule.finrank_eq_zero.mp h₀).le (f.mapW 0 ⟨x, hx, rfl⟩)
  have e := f.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pull_surjective a v ν exc overNode square branches),
    finrank_top] at e
  rw [← classical_total, ← classical_total] at h₂
  have hker : finrank ℚ (LinearMap.ker f.toLinearMap) = 1 := by
    change finrank ℚ (HsingQ (TopCat.of (points U)) 1) + finrank ℚ (LinearMap.ker f.toLinearMap) =
      finrank ℚ (HsingQ (TopCat.of (points C)) 1) at e
    omega
  rw [h₀] at h₁
  exact (Submodule.eq_of_le_of_finrank_eq le (h₁.trans hker.symm)).symm

section Loop

/-- The indicator of one branch represents a class in H⁰(E). -/
theorem indicator_exists (i : Fin 2) :
    ∃ t : cohom ℚ (points E) 0, ∀ x, value x t = if branches x = i then 1 else 0 := by
  have : Finite (points E) := Finite.of_equiv _ branches.symm
  apply exists_value
  rintro x y ⟨p⟩
  have h := p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)
  rw [h]

def indicator (i : Fin 2) : cohom ℚ (points E) 0 :=
  (indicator_exists branches i).choose

theorem indicator_value (i : Fin 2) (x : points E) :
    value x (indicator branches i) = if branches x = i then 1 else 0 :=
  (indicator_exists branches i).choose_spec x

/-- The connecting class of a branch, transported by proper excision.
Choosing the other branch reverses the orientation of the self-loop. -/
def branchClass (i : Fin 2) : HsingQ (TopCat.of (points C)) 1 :=
  (MHSCat.forget.mapIso (normalizationIso a v ν exc overNode square)).toLinearEquiv.symm
    ((relativeDelta s 0 a rfl).toLinearMap (indicator branches i))

omit [PathConnectedSpace (points U)] in
theorem reverse :
    branchClass a v ν exc overNode square branches 0 =
      -branchClass a v ν exc overNode square branches 1 := by
  have sum : indicator branches 0 + indicator branches 1 =
      (singularPull s 0 a).toLinearMap (constClass _ 1) := by
    change _ = pullH ℚ (a.an (Sp.pt s)) 0 _
    rw [pullH_constClass]
    apply value_ext
    intro x
    rw [map_add, indicator_value, indicator_value, value_constClass]
    generalize branches x = i
    fin_cases i <;> norm_num
  apply eq_neg_of_add_eq_zero_left
  unfold branchClass
  erw [← map_add, ← map_add, sum, (relative_exact s 0 a rfl).2.1.apply_apply_eq_zero, map_zero]
  rfl

theorem branch_ne_zero (i : Fin 2) :
    branchClass a v ν exc overNode square branches i ≠ 0 := by
  intro h
  let he := (MHSCat.forget.mapIso
    (normalizationIso a v ν exc overNode square)).toLinearEquiv.symm
  have hz : (relativeDelta s 0 a rfl).toLinearMap (indicator branches i) = 0 :=
    he.injective (h.trans (map_zero he).symm)
  obtain ⟨y, hy⟩ := ((relative_exact s 0 a rfl).2.1 _).mp hz
  let x := branches.symm i
  let z := branches.symm i.rev
  have same : value x (indicator branches i) = value z (indicator branches i) := by
    rw [← hy]
    change value x (pullH ℚ _ 0 y) = value z (pullH ℚ _ 0 y)
    rw [pullH_apply, value_pull, value_pull]
    exact value_joined y (PathConnectedSpace.joined _ _)
  have rev : i.rev ≠ i := by fin_cases i <;> decide
  simp [indicator_value, x, z, rev] at same

/-- The H⁰ indicator is of Hodge type (0,0). -/
def indicatorMap (i : Fin 2) :
    MHS.Hom (MHS.tate 0) (schemeMHS s 0 E) where
  toLinearMap := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (indicator branches i)
  mapW k := by
    rw [scheme_degree_zero, MHS.tate_W]
    simp only [h0, MHS.tateSpace]
    split <;> simp
  mapF k := by
    rw [scheme_degree_zero, MHS.tate_F]
    simp only [h0, MHS.tateSpace]
    split <;> simp

/-- The oriented self-loop generates gr₀ as a rational Tate structure. -/
def loopIso (i : Fin 2) :
    MHSCat.of (MHS.tate 0) ≅ MHSCat.of ((H1 C).grWeight 0) := by
  let q : MHS.Hom (relativeMHS s 1 a) (H1 C) :=
    MHSCat.hom (normalizationIso a v ν exc overNode square).inv
  let f : MHS.Hom (MHS.tate 0) (H1 C) :=
    q.comp ((relativeDelta s 0 a rfl).comp (indicatorMap branches i))
  have h : f.toLinearMap 1 = branchClass a v ν exc overNode square branches i := by
    change q.toLinearMap
      ((relativeDelta s 0 a rfl).toLinearMap ((1 : ℚ) • indicator branches i)) = _
    rw [one_smul]
    rfl
  have hi : Function.Injective f.toLinearMap := by
    intro x y eq
    apply smul_left_injective ℚ (show f.toLinearMap 1 ≠ 0 by
      rw [h]
      exact branch_ne_zero a v ν exc overNode square branches i)
    change x • f.toLinearMap 1 = y • f.toLinearMap 1
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact eq
  have hr : LinearMap.range f.toLinearMap ≤ (H1 C).W 0 := by
    rintro _ ⟨x, rfl⟩
    exact f.mapW 0 ⟨x, by rw [MHS.tate_W, ite_eq_left (by decide)]; exact Submodule.mem_top, rfl⟩
  let g := f.liftSub ((H1 C).isSub_W 0) hr
  have ig : Function.Injective g.toLinearMap := fun _ _ e => hi (congrArg Subtype.val e)
  have dim : finrank ℚ ℚ = finrank ℚ ((H1 C).W 0) := by
    rw [step a v ν exc overNode square branches 0 le_rfl, PuncturedCurve.weight_zero pair,
      finrank_self]
  have sg := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp ig
  let p := ((H1 C).isSub_previous 0).projection
  have ip : Function.Bijective p.toLinearMap :=
    MHS.weightProjection_bijective_of_bot _ 0 (Submodule.finrank_eq_zero.mp (classical_negative C))
  let φ : MHSCat.of (MHS.tate 0) ⟶ MHSCat.of ((H1 C).grWeight 0) := MHSCat.ofHom (p.comp g)
  have := MHSCat.isIso_of_bijective φ
    (ip.comp (show Function.Bijective g.toLinearMap from ⟨ig, sg⟩))
  exact asIso φ

end Loop

/-- The weight-one structure is exactly H¹ of the compact normalization.
This is the genus contribution of the vertex. -/
def vertexIso [Finite (points D)] :
    MHSCat.of ((H1 C).grWeight 1) ≅ MHSCat.of (H1 X) :=
  positiveIso a v ν exc overNode square branches 1 (by decide) ≪≫
    PuncturedCurve.weightOneIso pair dimX

/-- The punctures still give the entire top grade after the branches are glued. -/
def punctureIso :
    letI := Module.Finite.equiv (PuncturedCurve.boundaryEquiv pair dimX)
    MHSCat.of ((H1 C).grWeight 2) ≅
      MHSCat.of (MHS.tateSpace (Boundary.reducedHomology
        (Boundary.SmoothPair.branches s b).chains 0 (by decide)) (-1)) :=
  positiveIso a v ν exc overNode square branches 2 (by decide) ≪≫
    PuncturedCurve.boundaryIso pair dimX

include exc overNode square branches pair dimX in
/-- The vertex has genus one. Its one self-loop raises arithmetic genus
to two. The two legs are punctures and contribute one weight-two class. -/
theorem genus_two [PathConnectedSpace (points X)] [Finite (points D)]
    (genusOne : finrank ℚ (HsingQ (TopCat.of (points X)) 1) = 2)
    (twoLegs : Nat.card (points D) = 2) :
    multiplicity C 0 = 1 ∧ multiplicity C 1 = 2 ∧ multiplicity C 2 = 1 ∧
      finrank ℚ (HsingQ (TopCat.of (points C)) 1) = 4 := by
  obtain ⟨_, h₁, h₂, total⟩ := PuncturedCurve.weights pair dimX 1 2 genusOne twoLegs
  refine ⟨?_, (positive_rank a v ν exc overNode square branches 1 (by decide)).trans h₁,
    (positive_rank a v ν exc overNode square branches 2 (by decide)).trans h₂, ?_⟩
  · have e := graded_rank (H1 C) 0
    rw [show (0 : ℤ) - 1 = -1 by rfl, classical_negative, add_zero,
      step a v ν exc overNode square branches 0 le_rfl, PuncturedCurve.weight_zero pair] at e
    exact e
  · rw [classical_total, step a v ν exc overNode square branches 2 (by decide),
      ← classical_total, total]

end StackMHS.Examples.NodalCurve
