module

public import StackMHS.Boundary.CechNaturality
public import StackMHS.Boundary.StrataComparison
public import StackMHS.Hodge.ProperPull
public import StackMHS.Boundary.TateAdjoint

/-!
# Proper pullback on the boundary comparison

A proper map of opens extending to a morphism of compactifications induces
the canonical proper pullback on compact supports. Any compatible map of
closed covers of the boundaries induces this same map under the signed
comparison. No choice of a preferred refinement or indexing is needed.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

open Compactified (supports supportIso weightEquiv)
open Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {U V : SchFT K} {ι ι' : Type} [Finite ι] [Finite ι']

/-- Proper pullback on the canonical compact support models. -/
abbrev compactPull (A : Compactification U) (B : Compactification V)
    (g : U ⟶ V) [IsProper g.hom] (i : ℤ) : supports s B i ⟶ supports s A i :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  letI : Nonempty (Compactification V) := ⟨B⟩
  properPull s i g

/-- Proper pullback restricted to weight zero. -/
abbrev compactPullZero (A : Compactification U) (B : Compactification V)
    (g : U ⟶ V) [IsProper g.hom] (i : ℤ) :
    (supports s B i).str.W 0 →ₗ[ℚ] (supports s A i).str.W 0 :=
  (MHSCat.hom (compactPull s A B g i)).weightMap 0

namespace Map

variable {A : Compactification U} {B : Compactification V}
  {D : ClosedFamily A.boundary ι} {D' : ClosedFamily B.boundary ι'}
  (f : Map D D' A.inclusion B.inclusion) (g : U ⟶ V) [IsProper g.hom]
  (e : A.j ≫ f.ambient = g ≫ B.j)

include e in
theorem support_naturality (i : ℤ) :
    compactPull s A B g i ≫ (supportIso s A i).hom =
      (supportIso s B i).hom ≫ MHSCat.ofHom
        (relativePull s i A.inclusion B.inclusion f.ambient f.cover.right f.comm) := by
  let : Nonempty (Compactification U) := ⟨A⟩
  let : Nonempty (Compactification V) := ⟨B⟩
  let l : Extension A B g := ⟨f.ambient, e⟩
  have h : l.pair = (Arrow.homMk f.cover.right f.ambient f.comm :
      Arrow.mk A.inclusion ⟶ Arrow.mk B.inclusion) :=
    Extension.pair_ext rfl
  have hn := properPull_model s i l
  unfold Extension.pull at hn
  rw [h] at hn
  exact hn

include e in
theorem weight_naturality (i : ℤ) (x : (supports s B i).str.W 0) :
    weightEquiv s A i 0 (compactPullZero s A B g i x) =
      f.pullWeight s i (weightEquiv s B i 0 x) :=
  congrArg (fun t => (MHSCat.hom t).weightMap 0 x) (f.support_naturality s g e i)

variable [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]
  [Smooth B.ambient.π] [IsQuasiProjective B.ambient.π]
  (sm : D.SmoothIntersections) (sm' : D'.SmoothIntersections)

omit [Geo.Mixed] in
private theorem pieces_qp {T : SchFT K} (C : Compactification T) [IsQuasiProjective C.ambient.π]
    {J : Type} [Finite J] (E : ClosedFamily C.boundary J) (k : J) :
    IsQuasiProjective (E.piece k).π := by
  have : IsQuasiProjective C.boundary.π :=
    IsQuasiProjective.comp_isImmersion C.inclusion.hom C.ambient.π
  rw [← (E.inc k).over]
  exact IsQuasiProjective.comp_isImmersion (E.inc k).hom C.boundary.π

include e in
/-- The signed Čech comparison is natural for proper maps of the opens. -/
theorem compact_naturality (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (D'.branches (Sp.pt s) B.inclusion).chains k hk) :
    D.compactWeightZeroEquiv s A sm k hk (homologyMap
      (dualComplexMap (f.branches (Sp.pt s)).chainsMap) (augmentedDegree k hk) x) =
      compactPullZero s A B g (k + 1) (D'.compactWeightZeroEquiv s B sm' k hk x) := by
  have := pieces_qp A D
  have := pieces_qp B D'
  apply (weightEquiv s A (k + 1) 0).injective
  rw [f.weight_naturality s g e, compactWeightZeroEquiv, compactWeightZeroEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact f.reduced_naturality s sm sm' k hk x

include e in
/-- Proper pullback on compact supports is computed by the chain map
on distinct strata, including arbitrary closed refinements. -/
theorem strata_naturality (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (D'.strata (Sp.pt s) B.inclusion).chains k hk) :
    D.strataWeightZeroEquiv s A sm k hk (homologyMap
      (dualComplexMap (f.strataChains (Sp.pt s))) (augmentedDegree k hk) x) =
      compactPullZero s A B g (k + 1) (D'.strataWeightZeroEquiv s B sm' k hk x) := by
  let p := Sp.pt s
  let n := augmentedDegree k hk
  change D.compactWeightZeroEquiv s A sm k hk
    (homologyMap (dualComplexIso (D.strataIso p A.inclusion)).inv n
      (homologyMap (dualComplexMap (f.strataChains p)) n x)) =
    compactPullZero s A B g (k + 1) (D'.compactWeightZeroEquiv s B sm' k hk
      (homologyMap (dualComplexIso (D'.strataIso p B.inclusion)).inv n x))
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, f.dual_strataChains, homologyMap_comp]
  exact f.compact_naturality s g e sm sm' k hk _

include e sm sm' in
/-- Different lifts of the same proper map to the boundary cover
induce identical maps on reduced cohomology. -/
theorem lift_independence (f' : Map D D' A.inclusion B.inclusion)
    (e' : A.j ≫ f'.ambient = g ≫ B.j) (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (D'.strata (Sp.pt s) B.inclusion).chains k hk) :
    homologyMap (dualComplexMap (f.strataChains (Sp.pt s))) (augmentedDegree k hk) x =
    homologyMap (dualComplexMap (f'.strataChains (Sp.pt s))) (augmentedDegree k hk) x := by
  apply (D.strataWeightZeroEquiv s A sm k hk).injective
  rw [f.strata_naturality s g e sm sm', f'.strata_naturality s g e' sm sm']

include e sm sm' in
/-- The same choice independence holds covariantly on reduced homology. -/
theorem lift_independence_homology (f' : Map D D' A.inclusion B.inclusion)
    (e' : A.j ≫ f'.ambient = g ≫ B.j) (k : ℤ) (hk : -1 ≤ k)
    (x : reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk) :
    homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk) x =
    homologyMap (f'.strataChains (Sp.pt s)) (augmentedDegree k hk) x := by
  let L := (D'.strata (Sp.pt s) B.inclusion).chains
  let n := augmentedDegree k hk
  have : FiniteDimensional ℚ (L.X n) := D'.finite_strata_chains (Sp.pt s) B.inclusion n
  apply (homologyDualEquiv L n).injective
  apply LinearMap.ext
  intro y
  change homologyToDual _ _ (homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk) x) y =
    homologyToDual _ _ (homologyMap (f'.strataChains (Sp.pt s)) (augmentedDegree k hk) x) y
  rw [homologyToDual_natural_apply, homologyToDual_natural_apply,
    f.lift_independence s g e sm sm' f' e']

open OAI.NumberTheory.Transcendence.Betti

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (p' : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) V).tensor
    (supports s B (k + 1)).str) (MHS.tate (-(d : ℤ))))

include e in
/-- The homological comparison commutes with any pushforward adjoint to
proper pullback for the two chosen pairings. No geometric trace is assumed
to have been constructed. -/
theorem comparison_naturality
    (t : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
        cohom ℚ (V.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (ht : ∀ x (y : supports s B (k + 1)),
      p' (t x ⊗ₜ[ℚ] y) = p (x ⊗ₜ[ℚ] MHSCat.hom (compactPull s A B g (k + 1)) y))
    (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1)) :
    homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk)
      (D.strataComparison s A sm d k hk p x) =
      D'.strataComparison s B sm' d k hk p' (t x) := by
  let L := (D'.strata (Sp.pt s) B.inclusion).chains
  let n := augmentedDegree k hk
  have : FiniteDimensional ℚ (L.X n) := D'.finite_strata_chains (Sp.pt s) B.inclusion n
  apply (homologyDualEquiv L n).injective
  apply LinearMap.ext
  intro y
  change homologyToDual _ _ (homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk)
    (D.strataComparison s A sm d k hk p x)) y =
      homologyToDual _ _ (D'.strataComparison s B sm' d k hk p' (t x)) y
  rw [homologyToDual_natural_apply, D.strataComparison_eval, D'.strataComparison_eval,
    f.strata_naturality s g e sm sm', ht]
  rfl

include e in
/-- A perfect target pairing supplies the required adjoint in MHS. -/
theorem comparison_adjoint (hp' : (TensorProduct.curry p'.toLinearMap).IsPerfPair)
    (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1)) :
    homologyMap (f.strataChains (Sp.pt s)) (augmentedDegree k hk)
      (D.strataComparison s A sm d k hk p x) =
      D'.strataComparison s B sm' d k hk p'
        (p.tateAdjoint p' hp' (MHSCat.hom (compactPull s A B g (k + 1))) x) :=
  f.comparison_naturality s g e sm sm' d k hk p p'
    (p.tateAdjoint p' hp' (MHSCat.hom (compactPull s A B g (k + 1)))).toLinearMap
    (p.tateAdjoint_pair p' hp' _) x

end Map

end StackMHS.Boundary.ClosedFamily
