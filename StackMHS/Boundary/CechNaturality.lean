module

public import StackMHS.Boundary.FamilyMap
public import StackMHS.Boundary.CochainNaturality

/-!
# Naturality of the augmented comparison

A map of covers over a square of pairs induces a pullback on component
cochains agreeing with relative pullback on W₀. We check the two low
degrees on cycles and use naturality of the three-term comparison in
higher degrees.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti StackMHS.Betti
open StackMHS.Weights.SimplicialTower
open scoped StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

variable {ι ι' : Type} [Finite ι] [Finite ι']

section Betti

variable {S : Scheme.{0}} {Z X Z' X' : SFT S} {u : Z ⟶ X} {u' : Z' ⟶ X'}
  {D : ClosedFamily Z ι} {D' : ClosedFamily Z' ι'} (s : S.pt ℂ)

theorem augmentationKernel_π (D : ClosedFamily Z ι) (u : Z ⟶ X)
    (z : (D.branches s u).ordinary.cycles 0) :
    (D.augmentationKernel s u ((D.branches s u).ordinary.homologyπ 0 z)).val =
      D.ambient s u ((D.branches s u).ordinary.iCycles 0 z) :=
  Cochain.initial_π _ (D.ambient s u) _ (Submodule.subtype_injective _) (D.ambient_cycles s u) z

abbrev shiftWindow (D : ClosedFamily Z ι) (u : Z ⟶ X) (n : ℕ) :
    (D.branches s u).ordinary.sc' (n + 1) (n + 2) (n + 3) ≅
    (componentCochains s D.arrow.cechNerve).sc' n (n + 1) (n + 2) :=
  ShortComplex.isoMk (D.shiftTerm s u n) (D.shiftTerm s u (n + 1)) (D.shiftTerm s u (n + 2))
    (D.shift_d s u n) (D.shift_d s u (n + 1))

namespace Map

variable (f : Map D D' u u')

theorem ambient_naturality (x : (D'.branches s u').ordinary.X 0) :
    D.ambient s u ((f.ordinaryPull s).f 0 x) =
      pullH ℚ (f.ambient.an s) 0 (D'.ambient s u' x) := by
  apply value_ext
  intro z
  have he (X : SFT S) (x : ZerothHomotopy (X.pt s) → ℚ) (y : X.pt s) :
      value y ((valueLinearEquiv (X := X.pt s) (R := ℚ) (A := ℚ)).symm x) = x (.mk y) :=
    congrFun ((valueLinearEquiv (X := X.pt s) (R := ℚ) (A := ℚ)).apply_symm_apply x) (.mk y)
  rw [pullH_apply, value_pull, ClosedFamily.ambient, ClosedFamily.ambient, he, he]
  rfl

theorem augmentationKernel_naturality (x : (D'.branches s u').ordinary.homology 0) :
    (D.augmentationKernel s u (homologyMap (f.ordinaryPull s) 0 x)).val =
      pullH ℚ (f.ambient.an s) 0 (D'.augmentationKernel s u' x).val := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  rw [homologyMap_on_cycle, augmentationKernel_π, augmentationKernel_π,
    cyclesMap_apply, f.ambient_naturality]

theorem vertex_naturality (x : H0 s Z') :
    (f.ordinaryPull s).f 1 (D'.vertex s u' x) =
      D.vertex s u (pullH ℚ (f.cover.right.an s) 0 x) := by
  funext z
  obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.level 0).pt s) z
  rw [D.vertex_apply, pullH_apply, value_pull]
  change value ((f.levelMap 0 ≫ D'.levelBase 0).an s z) x =
    value ((D.levelBase 0 ≫ f.cover.right).an s z) x
  rw [f.levelMap_base]

theorem vertexClass_naturality (x : H0 s Z') :
    homologyMap (f.ordinaryPull s) 1 (D'.vertexClass s u' x) =
      D.vertexClass s u (pullH ℚ (f.cover.right.an s) 0 x) :=
  Cochain.classOf_natural _ 0 (LinearEquiv.refl _ _) _ (D'.vertex_injective s u')
    (D'.vertex_cycles s u') (LinearEquiv.refl _ _) _ (D.vertex_injective s u) (D.vertex_cycles s u)
    (f.ordinaryPull s) x _ (f.vertex_naturality s x)

/-- After shifting, pullback is exactly the Čech component map. -/
@[reassoc] theorem shiftIso_naturality (n : ℕ) :
    homologyMap (f.ordinaryPull s) (n + 2) ≫ (D.shiftIso s u n).hom =
      (D'.shiftIso s u' n).hom ≫
        homologyMap (componentPull s (Arrow.mapCechNerve f.cover)) (n + 1) :=
  Cochain.window_natural (f.ordinaryPull s) (componentPull s (Arrow.mapCechNerve f.cover))
    (n + 1) n (D'.shiftWindow s u' n) (D.shiftWindow s u n) (by
      apply ShortComplex.hom_ext <;> rfl)

end Map

end Betti

namespace Map

variable {K : Type} [Field K] [Geo.Mixed] {Z X Z' X' : SchFT K} {u : Z ⟶ X} {u' : Z' ⟶ X'}
  {D : ClosedFamily Z ι} {D' : ClosedFamily Z' ι'} (s : K →+* ℂ) (f : Map D D' u u')

/-- The relative cohomology pullback on W₀ associated to the square of pairs. -/
abbrev pullWeight (i : ℤ) :
    (relativeMHS s i u').W 0 →ₗ[ℚ] (relativeMHS s i u).W 0 :=
  (relativePull s i u u' f.ambient f.cover.right f.comm).weightMap 0

theorem relativeZero_naturality (x : (D'.branches (Sp.pt s) u').ordinary.homology 0) :
    D.relativeZero s u (homologyMap (f.ordinaryPull (Sp.pt s)) 0 x) =
      f.pullWeight s 0 (D'.relativeZero s u' x) := by
  apply (SmoothPair.zeroEquiv s u).injective
  apply Subtype.ext
  rw [relativeZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    f.augmentationKernel_naturality, SmoothPair.zeroEquiv_apply, pullWeight,
    MHS.Hom.weightMap_apply, relativePull_toLinearMap, πH_relPullH, ← SmoothPair.zeroEquiv_apply,
    relativeZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

variable [Smooth X.π] [IsQuasiProjective X.π] [Smooth X'.π] [IsQuasiProjective X'.π]

theorem relativeOne_naturality (x : (D'.branches (Sp.pt s) u').ordinary.homology 1) :
    D.relativeOne s u (homologyMap (f.ordinaryPull (Sp.pt s)) 1 x) =
      f.pullWeight s 1 (D'.relativeOne s u' x) := by
  obtain ⟨y, rfl⟩ := D'.vertexClass_surjective (Sp.pt s) u' x
  apply Subtype.ext
  rw [f.vertexClass_naturality, relativeOne_vertexClass, pullWeight, MHS.Hom.weightMap_apply,
    relativePull_toLinearMap, relativeOne_vertexClass, relPullH_δH]

variable [∀ i, IsQuasiProjective (D.piece i).π] [∀ i, IsQuasiProjective (D'.piece i).π]
  (sm : D.SmoothIntersections) (sm' : D'.SmoothIntersections)

theorem positive_naturality (n : ℕ) (hn : 0 < n) (x : (D'.cochains s).homology n) :
    D.relativePositiveEquiv s sm u n hn
        (homologyMap (componentPull (Sp.pt s) (Arrow.mapCechNerve f.cover)) n x) =
      f.pullWeight s (n + 1 : ℤ) (D'.relativePositiveEquiv s sm' u' n hn x) := by
  apply Subtype.ext
  rw [relativePositiveEquiv, relativePositiveEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    D.weightZeroEquiv_naturality D' s sm sm', pullWeight, MHS.Hom.weightMap_apply,
    BinaryClosedCover.shiftWeightZero_apply, BinaryClosedCover.shiftWeightZero_apply,
    MHS.Hom.weightMap_apply, relativePull_toLinearMap, singularPull_toLinearMap, relPullH_δH]

theorem ordinary_naturality (n : ℕ) (x : (D'.branches (Sp.pt s) u').ordinary.homology n) :
    D.ordinaryEquiv s u sm n (homologyMap (f.ordinaryPull (Sp.pt s)) n x) =
      f.pullWeight s n (D'.ordinaryEquiv s u' sm' n x) := by
  match n with
  | 0 => exact f.relativeZero_naturality s x
  | 1 => exact f.relativeOne_naturality s x
  | n + 2 =>
    change D.relativePositiveEquiv s sm u (n + 1) (by omega)
      ((D.shiftIso (Sp.pt s) u n).hom (homologyMap (f.ordinaryPull (Sp.pt s)) (n + 2) x)) =
        f.pullWeight s _ (D'.relativePositiveEquiv s sm' u' (n + 1) (by omega)
          ((D'.shiftIso (Sp.pt s) u' n).hom x))
    rw [← ModuleCat.comp_apply, f.shiftIso_naturality]
    exact f.positive_naturality s sm sm' (n + 1) (by omega) _

/-- Naturality of the signed comparison for the relative cohomology of the pair. -/
theorem relative_naturality (n : ℕ)
    (x : (dualComplex (D'.branches (Sp.pt s) u').chains).homology n) :
    D.relativeEquiv s u sm n
        (homologyMap (dualComplexMap (f.branches (Sp.pt s)).chainsMap) n x) =
      f.pullWeight s n (D'.relativeEquiv s u' sm' n x) := by
  change D.ordinaryEquiv s u sm n ((D.signedIso (Sp.pt s) u n).hom
    (homologyMap (dualComplexMap (f.branches (Sp.pt s)).chainsMap) n x)) =
      f.pullWeight s n (D'.ordinaryEquiv s u' sm' n ((D'.signedIso (Sp.pt s) u' n).hom x))
  rw [← ModuleCat.comp_apply, f.signedIso_naturality]
  exact f.ordinary_naturality s sm sm' n _

omit [Smooth X.π] [IsQuasiProjective X.π] [Smooth X'.π] [IsQuasiProjective X'.π]
  [∀ i, IsQuasiProjective (D.piece i).π] [∀ i, IsQuasiProjective (D'.piece i).π] in
theorem reindex_pull {i j : ℤ} (h : i = j) (x : (relativeMHS s i u').W 0) :
    SmoothPair.reindex s u h (f.pullWeight s i x) =
      f.pullWeight s j (SmoothPair.reindex s u' h x) := by
  subst j
  rfl

theorem reduced_naturality (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (D'.branches (Sp.pt s) u').chains k hk) :
    D.reducedWeightZeroEquiv s u sm k hk (homologyMap
      (dualComplexMap (f.branches (Sp.pt s)).chainsMap) (augmentedDegree k hk) x) =
      f.pullWeight s (k + 1) (D'.reducedWeightZeroEquiv s u' sm' k hk x) := by
  rw [reducedWeightZeroEquiv, reducedWeightZeroEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, f.relative_naturality s sm sm', f.reindex_pull]

end Map

end StackMHS.Boundary.ClosedFamily
