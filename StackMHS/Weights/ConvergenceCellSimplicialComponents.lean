module

public import StackMHS.Weights.ConvergenceCellSimplicialBottom

/-!
# Simplicial cohomology of the path components of the levels

Take ordinary rational functions on π₀ of the analytic fiber of each
simplicial level. The alternating coface complex is unnormalized and
unaugmented. Its natural chain isomorphism with the rational H⁰ row uses
evaluation of singular H⁰ on components. For smooth quasi-projective
levels through degree n+1 it computes the weight-zero subspace of Hⁿ.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite AlgebraicTopology
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

section Components

variable {S : Scheme.{0}} (s : S.pt ℂ) {A B : SFT S}

/-- The map of path components of analytic fibers. -/
def componentMap (f : A ⟶ B) : ZerothHomotopy (A.pt s) → ZerothHomotopy (B.pt s) :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f.an s x))
    (fun _ _ p => ZerothHomotopy.sound (p.map (f.an s).continuous))

@[simp] theorem componentMap_mk (f : A ⟶ B) (x : A.pt s) :
    componentMap s f (.mk x) = .mk (f.an s x) := rfl

/-- Rational functions on the finite set of components, with pullback. -/
def componentFunctor : (SFT S)ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj A := ModuleCat.of ℚ (ZerothHomotopy (A.unop.pt s) → ℚ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (componentMap s f.unop))
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    change a (.mk (SFT.Hom.an (𝟙 A.unop) s x)) = a (.mk x)
    rw [SFT.id_an]
    rfl
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    change a (.mk (SFT.Hom.an (g.unop ≫ f.unop) s x)) = a (.mk (f.unop.an s (g.unop.an s x)))
    rw [SFT.comp_an]
    rfl

/-- Evaluation of a Betti class on components, before any weight bounds. -/
def componentValues (A : SFT S) :
    (Cell.single A).HB s ℚ 0 ≃ₗ[ℚ] (ZerothHomotopy (A.pt s) → ℚ) :=
  (Cell.singleB s ℚ 0 A).trans Betti.valueLinearEquiv

theorem componentValues_pull (f : A ⟶ B) (a : (Cell.single B).HB s ℚ 0)
    (x : ZerothHomotopy (A.pt s)) :
    componentValues s A (Cell.pullB s ℚ 0 (Cell.singleMap f) a) x =
      componentValues s B a (componentMap s f x) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  unfold componentValues
  rw [LinearEquiv.trans_apply, Cell.singleB_pullB]
  exact Betti.value_pull (f.an s) _ x

variable (Y : SimplicialObject (SFT S))

/-- Ordinary simplicial cochains of the path components, starting in degree zero. -/
abbrev componentCochains : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  (alternatingCofaceMapComplex _).obj (Y.rightOp ⋙ componentFunctor s)

theorem componentCochains_d (p : ℕ) : (componentCochains s Y).d p (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (componentFunctor s).map (Y.δ i).op := by
  exact CochainComplex.of_d (fun n => (Y.rightOp ⋙ componentFunctor s).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (Y.rightOp ⋙ componentFunctor s)) p

/-- Each differential is the alternating sum of restrictions along the faces. -/
theorem componentCochains_d_apply (p : ℕ) (a : ZerothHomotopy ((Y _⦋p⦌).pt s) → ℚ)
    (x : ZerothHomotopy ((Y _⦋p + 1⦌).pt s)) :
    (((componentCochains s Y).d p (p + 1)).hom a :
      ZerothHomotopy ((Y _⦋p + 1⦌).pt s) → ℚ) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • a (componentMap s (Y.δ i) x) := by
  erw [componentCochains_d, ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ i : Fin (p + 2), fun x : ZerothHomotopy ((Y _⦋p + 1⦌).pt s) =>
    (-1 : ℤ) ^ i.val • a (componentMap s (Y.δ i) x)) x = _
  rw [Finset.sum_apply]

variable {Y} {X : SimplicialObject (SFT S)}

/-- Pullback by a morphism of simplicial schemes on the cochains of components. -/
abbrev componentPull (f : X ⟶ Y) : componentCochains s Y ⟶ componentCochains s X :=
  (alternatingCofaceMapComplex _).map (Functor.whiskerRight f.rightOp (componentFunctor s))

theorem componentPull_apply (f : X ⟶ Y) (p : ℕ)
    (a : ZerothHomotopy ((Y _⦋p⦌).pt s) → ℚ) (x : ZerothHomotopy ((X _⦋p⦌).pt s)) :
    ((componentPull s f).f p a : ZerothHomotopy ((X _⦋p⦌).pt s) → ℚ) x =
      a (componentMap s (f.app (op ⦋p⦌)) x) := rfl

end Components

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))

/-- Pullback on the full row of Hodge structures. -/
abbrev rowPull (q : ℕ) (f : X ⟶ Y) : row s Y q ⟶ row s X q :=
  (alternatingCofaceMapComplex _).map (Functor.whiskerRight f.rightOp (schemeFunctor s q))

/-- Evaluation is natural in the scheme. -/
def componentNatIso :
    schemeFunctor s 0 ⋙ MHSCat.forget ≅ componentFunctor (Sp.pt s) :=
  NatIso.ofComponents (fun A => (componentValues (Sp.pt s) A.unop).toModuleIso) (by
    intro A B f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    exact componentValues_pull (Sp.pt s) f.unop a x)

/-- The rational realization of the degree-zero row. -/
abbrev rationalRow :=
  (MHSCat.forget.mapHomologicalComplex _).obj (row s Y 0)

/-- Evaluation identifies the full alternating H⁰ row with ordinary cochains of π₀. -/
def componentIso : rationalRow s Y ≅ componentCochains (Sp.pt s) Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (componentNatIso s).app (op (Y _⦋p⦌))) (by
      intro p m h
      change p + 1 = m at h
      subst m
      change _ ≫ _ = MHSCat.forget.map ((row s Y 0).d p (p + 1)) ≫ _
      rw [componentCochains_d, row_d]
      erw [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      exact congrArg (_ • ·) ((componentNatIso s).hom.naturality (Y.δ i).op).symm)

theorem componentIso_naturality (f : X ⟶ Y) :
    (MHSCat.forget.mapHomologicalComplex _).map (rowPull s Y 0 f) ≫ (componentIso s X).hom =
      (componentIso s Y).hom ≫ componentPull (Sp.pt s) f := by
  ext p : 1
  exact (componentNatIso s).hom.naturality (f.app (op ⦋p⦌)).op

/-- The cohomology of the π₀ complex is W₀ on simplicial Betti cohomology. -/
def componentWeightZeroEquiv {l n : ℕ}
    (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
    (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π) (h : n < l) :
    (componentCochains (Sp.pt s) Y).homology n ≃ₗ[ℚ] (simplicialMHS s n Y).W 0 :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (componentIso s Y).symm).toLinearEquiv.trans (smoothRowWeightZeroEquiv s Y sm qp h)

end StackMHS.Weights.SimplicialTower
