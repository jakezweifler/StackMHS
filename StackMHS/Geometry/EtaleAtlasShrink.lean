/-
The refinement of a stack chart adapts the smooth construction by AxiomMath/Stacks
in StacksFrontier/AlgebraicGeometry/Stacks/QuasiCompactSmoothAffineChart.lean
(ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0).
We use AtlasShrink for the finite coproduct and retain relative étaleness.
-/
module

public import StackMHS.Geometry.FiniteTypeAtlas
public import StackMHS.Geometry.AtlasShrink
public import StacksFrontier.AlgebraicGeometry.Stacks.EtaleChartDiagramTest

/-!
# A single affine étale chart

The source of an étale presentation in the definition of a DM stack may have
arbitrarily many affine opens. Their images on the point space are open, so
quasi-compactness of the stack gives a finite subcover. The finite coproduct
of the selected opens is still étale over the stack.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Stack

universe w

namespace StackMHS.AtlasShrink

variable {W : Scheme.{0}}

theorem etale (I : Finset W.affineCover.I₀) : Etale (inclusion I) := by
  have : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (fun i : I => inferInstanceAs
    (Etale (W.affineCover.f i.val)))

/-- An open surjection from a scheme to a compact space remains surjective
when restricted to a finite family of affine opens. -/
theorem exists_etale_cover {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (m : W → Z) (ho : IsOpenMap m) (hs : Function.Surjective m) :
    ∃ I : Finset W.affineCover.I₀, Function.Surjective (m ∘ (inclusion I).base) := by
  classical
  let A (i : W.affineCover.I₀) := m '' Set.range (W.affineCover.f i)
  have hA : ∀ i, IsOpen (A i) := fun i => ho _ (W.affineCover.f i).isOpenMap.isOpen_range
  have hc : Set.univ ⊆ ⋃ i, A i := by
    rintro z _
    obtain ⟨w, rfl⟩ := hs z
    obtain ⟨i, y, rfl⟩ := W.affineCover.exists_eq w
    exact Set.mem_iUnion.mpr ⟨i, _, ⟨y, rfl⟩, rfl⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover A hA hc
  refine ⟨I, fun z => ?_⟩
  obtain ⟨i, hi, _, ⟨y, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ z))
  refine ⟨(Sigma.ι (fun j : I => W.affineCover.X j.val) ⟨i, hi⟩) y, ?_⟩
  change m (inclusion I _) = _
  rw [← Scheme.Hom.comp_apply, inclusion, Sigma.ι_comp_desc]

end StackMHS.AtlasShrink

namespace StackMHS.EtaleAtlas

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)

theorem smooth_of_etale {U : BigFppfOver B S hS} (a : schemeStack.{0,w} B S hS U ⟶ X)
    (he : IsRelativelyEtale B S hS a.hom) : AlgebraicStacks.IsSmooth B S hS a :=
  hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{0,w,0} B S hS
    (fun _ _ k => Space.IsSmooth B S hS k) X.property a.hom he.1
    (isRelativelySmooth_of_isRelativelyEtale B S hS a.hom he).2

/-- An étale chart of a smooth stack is a smooth scheme over the base. -/
theorem chart_smooth (hsm : AlgebraicStacks.IsSmooth B S hS (structureMorphism B S hS X))
    {U : BigFppfOver B S hS} (a : schemeStack.{0,w} B S hS U ⟶ X)
    (he : IsRelativelyEtale B S hS a.hom) : Smooth (B.inclusion.map U.hom) := by
  obtain ⟨g, hg, -⟩ := exists_schemeMap_of_schemeStackHom B S hS
    (Space.isSmoothLocalOnSourceAndTarget_smooth B S hS) (a ≫ structureMorphism B S hS X)
    (AlgebraicStacks.isSmooth_comp B S hS _ _ (smooth_of_etale X a he) hsm)
  have heq : g.left = U.hom := by simpa using Over.w g
  rw [← heq]
  exact hg

/-- The original étale atlas, viewed as a map of algebraic stacks. -/
theorem exists_chart (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) :
    ∃ (U : BigFppfOver B S hS) (a : schemeStack.{0,w} B S hS U ⟶ X),
      IsRelativelyEtale B S hS a.hom ∧ Stack.IsSurjective B S hS a := by
  obtain ⟨-, _, U, f, hf, ha⟩ := hDM
  exact ⟨U, Bicategory.InducedBicategory.mkHom f, ⟨hf, fun V y hy G hG he =>
    (ha V y hy G hG he).2⟩,
    (pointsMap_surjective_iff_isRelativelySurjective.{0,w,0} B S hS _ hf).mpr
      (fun V y hy G hG he => (ha V y hy G hG he).1)⟩

/-- Single affine relatively étale presentation of a quasi-compact DM stack. -/
theorem exists_affine (hX : IsQuasiCompactStack.{0,w} B S hS X.val X.property)
    (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) :
    ∃ (V : BigFppfOver B S hS) (a : schemeStack.{0,w} B S hS V ⟶ X),
      IsAffine V.left.obj ∧ IsRelativelyEtale B S hS a.hom ∧ Stack.IsSurjective B S hS a := by
  obtain ⟨U, a, hae, has⟩ := exists_chart X hDM
  have ha := smooth_of_etale X a hae
  let _ := pointTopology B S hS (schemeStack.{0,w} B S hS U).val
  let _ := pointTopology B S hS X.val
  let _ : CompactSpace (AlgebraicStacks.points B S hS X) := hX
  let φ := pointsHomeomorphScheme B S hS U
  let m : U.left.obj → AlgebraicStacks.points B S hS X := AlgebraicStacks.pointsMap B S hS a ∘ φ.symm
  have ho : IsOpenMap m := (AlgebraicStacks.isOpenMap_pointsMap B S hS a
    (AlgebraicStacks.isFlat_of_isSmooth B S hS a ha)
    (AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth B S hS a ha)).comp φ.symm.isOpenMap
  obtain ⟨I, hs⟩ := AtlasShrink.exists_etale_cover (W := U.left.obj) m ho (has.comp φ.symm.surjective)
  let p := AtlasShrink.inclusion I
  have hV : B.Contains (AtlasShrink.pieces I) := B.contains_sigma
    (fun i : I => U.left.obj.affineCover.X i.val)
    (fun i => B.contains_of_isOpenImmersion (U.left.obj.affineCover.f i.val) U.left.property)
  let V : BigFppfOver B S hS := Over.mk (⟨p ≫ B.inclusion.map U.hom⟩ : B.obj hV ⟶ B.obj hS)
  let _ := pointTopology B S hS (schemeFibredCategory B S hS V)
  let k : V ⟶ U := Over.homMk ⟨p⟩ rfl
  let b := schemeStackMap.{0,w} B S hS k
  refine ⟨V, b ≫ a, inferInstanceAs (IsAffine (AtlasShrink.pieces I)),
    isRelativelyEtale_comp B S hS _ _
      (isRelativelyEtale_schemeFibredCategoryMap B S hS k (AtlasShrink.etale I)) hae, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := hs z
  obtain ⟨y, hy⟩ := (pointsHomeomorphScheme B S hS V).surjective x
  refine ⟨y, ?_⟩
  rw [AlgebraicStacks.pointsMap_comp]
  rw [← hy] at hx
  change AlgebraicStacks.pointsMap B S hS a
    (φ.symm (((BigFppfOver.toScheme B S hS).map k).base (pointsHomeomorphScheme B S hS V y))) = z at hx
  rw [← pointsHomeomorphScheme_naturality B S hS k y, Homeomorph.symm_apply_apply] at hx
  exact hx

end StackMHS.EtaleAtlas
