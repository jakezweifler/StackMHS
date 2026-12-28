/-
The chart comparison adapts the atlas square of AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/Stacks/ClosedSubsetSeparationAlgebraicStack.lean,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0.
Here the square is used for projection of an orbit condition.
-/
module

public import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactFieldValuedPoint
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization

/-!
# Closed projection of an orbit condition

A smooth surjective atlas stays open and surjective after base change.
For a closed condition on a chart, the locus in the stack where the
entire fiber of the atlas satisfies it is closed. Universal closedness
then gives a closed locus on the parameter scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Stack

universe w

namespace StackMHS.Descent.AtlasRelation

attribute [local instance] pointTopology

private theorem closedProjection {Y Z T A : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] (f : Y → Z)
    (hf : IsOpenMap f) (hs : Function.Surjective f)
    (p : Z → T) (hp : IsClosedMap p) (a : Z → A)
    (r : Y → T) (q : Y → A) (hr : ∀ y, p (f y) = r y) (hq : ∀ y, a (f y) = q y)
    (C : Set Y) (hC : IsClosed C) :
    ∃ E : Set T, IsClosed E ∧ E ⊆ r '' C ∧
      ∀ y, (∀ z, r z = r y → q z = q y → z ∈ C) → r y ∈ E := by
  refine ⟨p '' (f '' Cᶜ)ᶜ, hp _ (hf _ hC.isOpen_compl).isClosed_compl, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨y, Classical.byContradiction fun h => hz ⟨y, h, rfl⟩, (hr y).symm⟩
  · intro y hy
    refine ⟨f y, ?_, hr y⟩
    rintro ⟨z, hz, h⟩
    exact hz (hy z ((hr z).symm.trans ((congrArg p h).trans (hr y)))
      ((hq z).symm.trans ((congrArg a h).trans (hq y))))

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)
    {U : Over S} (hU : B.Contains U.left)
    (π : schemeStack.{0,w} B S hS (Space.schemeSiteObject B hS hU) ⟶ X)

/-- The map from the underlying scheme points of a chart to the
topological space of points of the stack. -/
def chartPoints : U.left → AlgebraicStacks.points B S hS X :=
  letI := pointTopology B S hS (schemeFibredCategory B S hS (Space.schemeSiteObject B hS hU))
  AlgebraicStacks.pointsMap B S hS π ∘
    (pointsHomeomorphScheme B S hS (Space.schemeSiteObject B hS hU)).symm

set_option maxHeartbeats 1500000 in
/-- Project the closed condition that every representative satisfy a
closed condition on the chart. The last clause tests fibers via their
images on the parameter scheme and the original stack, which suffices
even though the map on topological points need not preserve products. -/
theorem exists_closed_projection
    (hsm : AlgebraicStacks.IsSmooth B S hS π) (hsur : Stack.IsSurjective B S hS π)
    (hp : AlgebraicStacks.UniversallyClosed B S hS (structureMorphism B S hS X))
    {T : Over S} (hT : B.Contains T.left)
    (C : Set ↥(pullback U.hom T.hom)) (hC : IsClosed C) :
    ∃ E : Set T.left, IsClosed E ∧ E ⊆ (pullback.snd U.hom T.hom) '' C ∧
      ∀ y : ↥(pullback U.hom T.hom),
        (∀ z : ↥(pullback U.hom T.hom),
          pullback.snd U.hom T.hom z = pullback.snd U.hom T.hom y →
          chartPoints X hU π (pullback.fst U.hom T.hom z) =
            chartPoints X hU π (pullback.fst U.hom T.hom y) → z ∈ C) →
        pullback.snd U.hom T.hom y ∈ E := by
  let f := structureMorphism B S hS X
  let W := Space.schemeSiteObject B hS hU
  let V := Space.schemeSiteObject B hS hT
  let s := Space.schemeSiteMapToBase B hS hU
  let k := Space.schemeSiteMapToBase B hS hT
  let θ : π ≫ f ≅ schemeStackMap.{0,w} B S hS s :=
    eqToIso ((comp_structureMorphism B S hS π).trans
      (eq_structureMorphism B S hS _ _).symm)
  let P := baseChangeSquare B S hS f k
  let D := atlasInnerSquare B S hS f π s θ k
  let A := sitePullbackObj B S hS s k
  let _ := pointTopology B S hS (schemeFibredCategory B S hS A)
  let _ := pointTopology B S hS (schemeFibredCategory B S hS V)
  let _ := pointTopology B S hS (schemeFibredCategory B S hS W)
  let _ := pointTopology B S hS (schemeStack.{0,w} B S hS V).val
  let _ := pointTopology B S hS D.pt.val
  have hD := isTwoFibreProduct_atlasInnerSquare B S hS f π s θ k
  have h1 : IsOpenMap (AlgebraicStacks.pointsMap B S hS D.fst) :=
    AlgebraicStacks.isOpenMap_pointsMap_of_isSmooth B S hS D.fst
      (AlgebraicStacks.isSmooth_baseChange B S hS π P.snd D hD hsm)
  have h2 : Function.Surjective (AlgebraicStacks.pointsMap B S hS D.fst) :=
    isSurjective_of_isTwoFibreProduct B S hS D.swap (Bicategory.isTwoFibreProduct_swap hD) hsur
  have h3 : IsClosedMap (AlgebraicStacks.pointsMap B S hS P.fst) :=
    hp _ (schemeStackMap.{0,w} B S hS k)
  let L := pointsHomeomorphScheme B S hS A
  let R := pointsHomeomorphScheme B S hS V
  let M := pointsHomeomorphScheme B S hS W
  let F := AlgebraicStacks.pointsMap B S hS D.fst ∘ L.symm
  let g := R ∘ AlgebraicStacks.pointsMap B S hS P.fst
  refine closedProjection F (h1.comp L.symm.isOpenMap) (h2.comp L.symm.surjective)
    g (R.isClosedMap.comp h3) (AlgebraicStacks.pointsMap B S hS P.snd)
    (pullback.snd U.hom T.hom) (chartPoints X hU π ∘ pullback.fst U.hom T.hom) ?_ ?_ C hC
  · intro y
    let x := L.symm y
    have h := congrFun (AlgebraicStacks.pointsMap_comp B S hS D.fst P.fst) x
    have e := congrFun (AlgebraicStacks.pointsMap_eq_of_hom₂ B S hS
      (atlasInnerSquare_fst_comp_iso B S hS f π s θ k).hom) x
    exact ((congrArg R (h.symm.trans e.symm)).trans
      (pointsHomeomorphScheme_naturality B S hS (sitePullbackSnd B S hS s k) x)).trans
      (congrArg (pullback.snd U.hom T.hom) (L.apply_symm_apply y))
  · intro y
    let x := L.symm y
    have h := congrFun (AlgebraicStacks.pointsMap_comp B S hS D.fst P.snd) x
    have e := congrFun (AlgebraicStacks.pointsMap_eq_of_hom₂ B S hS D.iso.hom) x
    have v := congrFun (AlgebraicStacks.pointsMap_comp B S hS D.snd π) x
    have t := congrFun (AlgebraicStacks.pointsMap_eq_of_hom₂ B S hS
      (atlasInnerSquare_snd_iso B S hS f π s θ k).hom) x
    have hq : AlgebraicStacks.pointsMap B S hS D.snd x =
        M.symm (pullback.fst U.hom T.hom y) := by
      refine t.symm.trans (M.eq_symm_apply.mpr ?_)
      exact (pointsHomeomorphScheme_naturality B S hS (sitePullbackFst B S hS s k) x).trans
        (congrArg (pullback.fst U.hom T.hom) (L.apply_symm_apply y))
    exact (h.symm.trans (e.trans v)).trans (congrArg (AlgebraicStacks.pointsMap B S hS π) hq)

end StackMHS.Descent.AtlasRelation
