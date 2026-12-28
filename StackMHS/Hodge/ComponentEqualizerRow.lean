module

public import StackMHS.Hodge.ComponentEqualizer
public import StackMHS.Hodge.Scheme

/-!
# The H⁰ row of a bisimplicial complex scheme

For every simplicial level in the outer direction we use the algebraic
coequalizer of connected components in the inner direction. Pullback on
these finite sets models every face and hence the alternating differential
of the H⁰ row. Evaluation is natural in the bisimplicial scheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

namespace StackMHS.Betti.ComponentEqualizer

/-- The comparison realizes the geometric H⁰ structure as type (0,0). -/
theorem zeroEquiv_structure (Z : SimplicialObject (SchFT ℂ)) :
    (simplicialMHS (RingHom.id ℂ) 0 Z).transport (zeroEquiv Z) =
      MHS.tateSpace (components Z → ℚ) 0 := by
  rw [simplicial_zero_eq]
  exact MHS.transport_eq_of_hom _ _ (MHS.tateMap 0 (zeroEquiv Z).toLinearMap) rfl

/-- The algebraic component calculation in mixed Hodge structures. -/
def zeroIso (Z : SimplicialObject (SchFT ℂ)) :
    MHSCat.of (simplicialMHS (RingHom.id ℂ) 0 Z) ≅
      MHSCat.of (MHS.tateSpace (components Z → ℚ) 0) :=
  MHS.transportIso _ (zeroEquiv Z) ≪≫ eqToIso (congrArg MHSCat.of (zeroEquiv_structure Z))

theorem zeroIso_linear (Z : SimplicialObject (SchFT ℂ)) :
    (MHSCat.hom (zeroIso Z).hom).toLinearMap = (zeroEquiv Z).toLinearMap := by
  have h (N : MHS (components Z → ℚ))
      (he : (simplicialMHS (RingHom.id ℂ) 0 Z).transport (zeroEquiv Z) = N) :
      (MHSCat.hom (MHS.transportIso _ (zeroEquiv Z) ≪≫
        eqToIso (congrArg MHSCat.of he)).hom).toLinearMap = (zeroEquiv Z).toLinearMap := by
    subst N
    rfl
  exact h _ (zeroEquiv_structure Z)

/-- Rational functions on the algebraic coequalizers, with pullback. -/
def functor : (SimplicialObject (SchFT ℂ))ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj Z := ModuleCat.of ℚ (components Z.unop → ℚ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (map f.unop))
  map_id Z := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    exact congrArg a (map_id x)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    exact congrArg a (map_comp g.unop f.unop x)

/-- The H⁰ calculation as an isomorphism of functors. -/
def zeroNatIso :
    simplicialFunctor (RingHom.id ℂ) 0 ⋙ MHSCat.forget ≅ functor :=
  NatIso.ofComponents (fun Z => (zeroEquiv Z.unop).toModuleIso) (by
    intro Z T f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    exact zeroEquiv_naturality f.unop a x)

variable (Y : SimplicialObject (SimplicialObject (SchFT ℂ)))

/-- The alternating complex of rational functions on the coequalizers. -/
abbrev cochains : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  (alternatingCofaceMapComplex _).obj (Y.rightOp ⋙ functor)

theorem cochains_d (p : ℕ) : (cochains Y).d p (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • functor.map (Y.δ i).op := by
  exact CochainComplex.of_d (fun n => (Y.rightOp ⋙ functor).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (Y.rightOp ⋙ functor)) p

/-- Omitting a branch acts by precomposition, with the usual alternating signs. -/
theorem cochains_d_apply (p : ℕ) (a : components (Y _⦋p⦌) → ℚ)
    (x : components (Y _⦋p + 1⦌)) :
    (((cochains Y).d p (p + 1)).hom a : components (Y _⦋p + 1⦌) → ℚ) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • a (map (Y.δ i) x) := by
  erw [cochains_d, ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ i : Fin (p + 2), fun x : components (Y _⦋p + 1⦌) =>
    (-1 : ℤ) ^ i.val • a (map (Y.δ i) x)) x = _
  rw [Finset.sum_apply]

/-- H⁰ in the inner variable, with the outer alternating coface differential. -/
abbrev row : CochainComplex MHSCat.{0} ℕ :=
  (alternatingCofaceMapComplex _).obj (Y.rightOp ⋙ simplicialFunctor (RingHom.id ℂ) 0)

theorem row_d (p : ℕ) : (row Y).d p (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      (simplicialFunctor (RingHom.id ℂ) 0).map (Y.δ i).op := by
  exact CochainComplex.of_d (fun n =>
      (Y.rightOp ⋙ simplicialFunctor (RingHom.id ℂ) 0).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (Y.rightOp ⋙ simplicialFunctor (RingHom.id ℂ) 0)) p

/-- Rational realization of the H⁰ row. -/
abbrev rationalRow := (MHSCat.forget.mapHomologicalComplex _).obj (row Y)

/-- The comparison on the entire alternating H⁰ row. -/
def rowIso : rationalRow Y ≅ cochains Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => zeroNatIso.app (op (Y _⦋p⦌))) (by
      intro p m h
      change p + 1 = m at h
      subst m
      change _ ≫ _ = MHSCat.forget.map ((row Y).d p (p + 1)) ≫ _
      rw [cochains_d, row_d]
      erw [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      exact congrArg (_ • ·) (zeroNatIso.hom.naturality (Y.δ i).op).symm)

variable {Y} {X : SimplicialObject (SimplicialObject (SchFT ℂ))}

/-- Pullback of functions on the coequalizers. -/
abbrev pull (f : X ⟶ Y) : cochains Y ⟶ cochains X :=
  (alternatingCofaceMapComplex _).map (Functor.whiskerRight f.rightOp functor)

theorem pull_apply (f : X ⟶ Y) (p : ℕ)
    (a : components (Y _⦋p⦌) → ℚ) (x : components (X _⦋p⦌)) :
    ((pull f).f p a : components (X _⦋p⦌) → ℚ) x =
      a (map (f.app (op ⦋p⦌)) x) := rfl

/-- Pullback on the H⁰ row in mixed Hodge structures. -/
abbrev rowPull (f : X ⟶ Y) : row Y ⟶ row X :=
  (alternatingCofaceMapComplex _).map
    (Functor.whiskerRight f.rightOp (simplicialFunctor (RingHom.id ℂ) 0))

theorem rowIso_naturality (f : X ⟶ Y) :
    (MHSCat.forget.mapHomologicalComplex _).map (rowPull f) ≫ (rowIso X).hom =
      (rowIso Y).hom ≫ pull f := by
  ext p : 1
  exact zeroNatIso.hom.naturality (f.app (op ⦋p⦌)).op

end StackMHS.Betti.ComponentEqualizer
