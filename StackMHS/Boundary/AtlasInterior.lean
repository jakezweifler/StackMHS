module

public import StackMHS.Boundary.AtlasPresentation
public import StackMHS.Geometry.OpenGroupoid
public import StackMHS.Geometry.PD.PairPull

/-!
# The open complement of a normal crossings presentation

The complement of the divisor is invariant, giving an open subgroupoid
of the atlas groupoid. Its nerve and the simplicial closed subscheme form
a closed-open pair in every degree. Thus the scheme-theoretic comparison
uses the very same pairs as the duality formalism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))

/-- Complement of the closed support in the scheme of objects. -/
abbrev interiorOpen := A.divisor.support.compl

theorem interior_invariant : IsInvariantOpen A.groupoid A.interiorOpen := by
  apply (isInvariantOpen_iff_preimage_eq A.groupoid A.interiorOpen).mpr
  have e := congrArg (fun I : A.groupoid.arrows.left.IdealSheafData => I.support.compl)
    A.invariant.symm
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at e
  exact e

variable [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- The actual groupoid presentation of the open complement. -/
def interior : Presentation (Sp K) :=
  Presentation.of (restrictInvariantOpen A.groupoid A.interiorOpen A.interior_invariant)

/-- The inclusion of the full invariant open subgroupoid. -/
abbrev interiorHom : GroupoidScheme.Hom A.interior.groupoid A.groupoid :=
  restrictInvariantOpenHom A.groupoid A.interiorOpen A.interior_invariant

scoped instance interior_objects_open : IsOpenImmersion A.interiorHom.mapObjects.left :=
  isOpenImmersion_restrictInvariantOpenHom_mapObjects _ _ _

scoped instance interior_arrows_open : IsOpenImmersion A.interiorHom.mapArrows.left :=
  isOpenImmersion_restrictInvariantOpenHom_mapArrows _ _ _

theorem interior_source_square :
    IsPullback (mapOver A.interiorHom.mapArrows) (source A.interior.groupoid)
      (source A.groupoid) (mapOver A.interiorHom.mapObjects) :=
  invariantSource_square A.groupoid A.interiorOpen A.interior_invariant

scoped instance interior_etale : Etale A.interior.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom A.interior_source_square) A.etaleSource

scoped instance interior_smooth [Smooth A.groupoid.objects.hom] :
    Smooth A.interior.groupoid.objects.hom := by
  rw [← Over.w A.interiorHom.mapObjects]
  infer_instance

/-- The simplicial open complement computed on the actual subgroupoid. -/
abbrev interiorNerve := nerve A.interior.groupoid

abbrev interiorImmersion : A.interiorNerve ⟶ A.ambient := nerveMap A.interiorHom

/-- The original atlas, its divisor, and its complement form a genuine pair. -/
theorem chart_truePair :
    SFT.TruePair ((objects A.groupoid).closedImm A.divisor) (mapOver A.interiorHom.mapObjects) :=
  SFT.truePair_closedImm (objects A.groupoid) A.divisor

/-- The same complementary pair at every simplicial level. -/
theorem interior_truePair (n : ℕ) :
    SFT.TruePair (A.immersion.app (op ⦋n⦌)) (A.interiorImmersion.app (op ⦋n⦌)) := by
  induction n with
  | zero =>
    have ho : IsPullback (A.interiorImmersion.app (op ⦋0⦌)) (objectsIso A.interior.groupoid).hom
        (objectsIso A.groupoid).hom (mapOver A.interiorHom.mapObjects) :=
      IsPullback.of_vert_isIso ⟨nerveMap_objects A.interiorHom⟩
    have hc := A.closedChartZero_square
    rw [A.chart_zero] at hc
    exact A.chart_truePair.of_pullback (SFT.isPullback_hom hc) (SFT.isPullback_hom ho)
  | succ n ih =>
    exact ih.of_pullback (SFT.isPullback_hom (A.closed_cartesian (Segal.tail n).op))
      (SFT.isPullback_hom (isPullback_nerveMap_tail A.interiorHom A.interior_source_square n))

/-- The actual range on schemes is the complement of the pulled-back support. -/
theorem interior_range (i : SimplexCategoryᵒᵖ) :
    Set.range (A.interiorImmersion.app i).hom = ((A.ideal i).support : Set (A.ambient.obj i).X)ᶜ :=
  (A.interior_truePair i.unop.len).range.trans
    (congrArg (·ᶜ) (A.ideal i).range_subschemeι)

/-- The complement is cartesian over all ambient simplicial maps. -/
theorem interior_cartesian {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback (A.interiorImmersion.app i) (A.interiorNerve.map f)
      (A.ambient.map f) (A.interiorImmersion.app j) :=
  SFT.isPullback_of_hom ((A.interior_truePair i.unop.len).pullback_open
    (A.interior_truePair j.unop.len) (SFT.isPullback_hom (A.closed_cartesian f))
    (congrArg SFT.Hom.hom (A.interiorImmersion.naturality f).symm))

theorem interiorNerve_smooth [Smooth A.groupoid.objects.hom] (n : ℕ) :
    Smooth (A.interiorNerve _⦋n⦌).π := by
  have : Smooth (objects A.interior.groupoid).π := A.interior_smooth
  have : Smooth (source A.interior.groupoid).hom :=
    inferInstanceAs (Smooth A.interior.groupoid.source.left)
  exact level_smooth A.interior.groupoid n

theorem interior_preimage {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    (A.ambient.map f).hom ⁻¹ᵁ (A.ideal j).support.compl = (A.ideal i).support.compl := by
  conv_rhs => rw [A.comap_ideal f, Scheme.IdealSheafData.support_comap]
  rfl

/-- The literal open complement of the pulled-back divisor at every simplex. -/
def levelwiseInterior : SimplicialObject (SchFT K) where
  obj i := (A.ambient.obj i).openSub (A.ideal i).support.compl
  map f := (A.ambient.map f).openSub _ _ (A.interior_preimage f).ge
  map_id i := by simp only [A.ambient.map_id, SFT.openSub_id]
  map_comp f g := by simp only [A.ambient.map_comp, SFT.openSub_comp]

def levelwiseImmersion : A.levelwiseInterior ⟶ A.ambient where
  app i := (A.ambient.obj i).openImm (A.ideal i).support.compl
  naturality _ _ _ := SFT.Hom.openSub_imm ..

private theorem open_iso {X U W : SchFT K} (u : U ⟶ X) (v : W ⟶ X)
    [IsOpenImmersion u.hom] [IsOpenImmersion v.hom] (he : Set.range u.hom = Set.range v.hom) :
    ∃ e : U ≅ W, e.hom ≫ v = u := by
  obtain ⟨f, hf⟩ := u.exists_lift_open (j := v) he.le
  obtain ⟨g, hg⟩ := v.exists_lift_open (j := u) he.ge
  have : Mono u := (SFT.forget _).mono_of_mono_map (inferInstanceAs (Mono u.hom))
  have : Mono v := (SFT.forget _).mono_of_mono_map (inferInstanceAs (Mono v.hom))
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono u, Category.assoc, hg, hf, Category.id_comp]
  · rw [← cancel_mono v, Category.assoc, hf, hg, Category.id_comp]

/-- The levelwise complement and the nerve agree over the ambient nerve. -/
theorem existsUnique_interiorNerveIso :
    ∃! e : A.interiorNerve ≅ A.levelwiseInterior,
      e.hom ≫ A.levelwiseImmersion = A.interiorImmersion := by
  have hm (i) : Mono (A.levelwiseImmersion.app i) := inferInstanceAs
    (Mono ((A.ambient.obj i).openImm (A.ideal i).support.compl))
  have h (i) : ∃ e : A.interiorNerve.obj i ≅ A.levelwiseInterior.obj i,
      e.hom ≫ A.levelwiseImmersion.app i = A.interiorImmersion.app i := by
    have : IsOpenImmersion (A.interiorImmersion.app i).hom :=
      (A.interior_truePair i.unop.len).openImm
    apply open_iso (A.interiorImmersion.app i)
      ((A.ambient.obj i).openImm (A.ideal i).support.compl)
    rw [interior_range, SFT.openImm_hom, Scheme.Opens.range_ι]
    rfl
  choose a ha using h
  let e : A.interiorNerve ≅ A.levelwiseInterior := NatIso.ofComponents a (by
    intro i j f
    rw [← cancel_mono (A.levelwiseImmersion.app j), Category.assoc, ha, Category.assoc,
      A.levelwiseImmersion.naturality, ← Category.assoc, ha, A.interiorImmersion.naturality])
  have he : e.hom ≫ A.levelwiseImmersion = A.interiorImmersion := by ext i : 1; exact ha i
  refine ⟨e, he, ?_⟩
  intro v hv
  apply Iso.ext
  ext b : 1
  rw [← cancel_mono (A.levelwiseImmersion.app b), ← NatTrans.comp_app,
    ← NatTrans.comp_app, hv, he]

def interiorNerveIso : A.interiorNerve ≅ A.levelwiseInterior :=
  A.existsUnique_interiorNerveIso.exists.choose

@[reassoc (attr := simp)] theorem interiorNerveIso_imm :
    A.interiorNerveIso.hom ≫ A.levelwiseImmersion = A.interiorImmersion :=
  A.existsUnique_interiorNerveIso.exists.choose_spec

end StackMHS.Boundary.NCAtlas
