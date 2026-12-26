module

public import StackMHS.Weights.SupportedKernel
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Highest grades take proper excision squares to pullbacks

The obstruction to lifting a compatible pair vanishes by comparison of
the two long exact sequences. The ambiguity of a lift is killed by the
weight bound on the exceptional locus in the preceding degree. We do
not need smoothness, nor the properness of X if the exceptional locus
is proper over the base field.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence

universe u

namespace StackMHS.MHSCat

abbrev forgetTypes := MHSCat.forget.{u} ⋙ CategoryTheory.forget (ModuleCat.{u} ℚ)

variable {X Y Z E : MHSCat.{u}} {p : X ⟶ Y} {z : X ⟶ Z} {d : Y ⟶ E} {q : Z ⟶ E}

/-- A pullback of rational mixed Hodge structures is jointly injective
on rational points. -/
theorem pullback_joint (h : IsPullback p z d q) {x x' : X}
    (hp : (hom p).toLinearMap x = (hom p).toLinearMap x')
    (hz : (hom z).toLinearMap x = (hom z).toLinearMap x') : x = x' :=
  Types.ext_of_isPullback (h.map forgetTypes) hp hz

/-- Compatible vectors lift through a pullback of mixed Hodge structures. -/
theorem pullback_lift (h : IsPullback p z d q) (y : Y) (v : Z)
    (he : (hom d).toLinearMap y = (hom q).toLinearMap v) :
    ∃ x : X, (hom p).toLinearMap x = y ∧ (hom z).toLinearMap x = v :=
  Types.exists_of_isPullback (h.map forgetTypes) y v he

private theorem square_apply {A B C D : MHSCat.{u}} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ C} {e : C ⟶ D} (eq : a ≫ b = c ≫ e) (x : A) :
    (hom b).toLinearMap ((hom a).toLinearMap x) =
      (hom e).toLinearMap ((hom c).toLinearMap x) :=
  congrArg (fun k : A ⟶ D => (hom k).toLinearMap x) eq

/-- Comparison of two exact rows of four terms. The first and fourth
vertical arrows are isomorphisms, and the first horizontal arrow of the
second row is injective. Then the middle square is a pullback. -/
theorem pullback_of_exact_rows {A B A' B' : MHSCat.{u}}
    (h : p ≫ d = z ≫ q) (a : A ⟶ X) (b : B ⟶ Y) (c : Z ⟶ A') (e : E ⟶ B')
    (l : A ≅ B) (r : A' ≅ B') (hl : a ≫ p = l.hom ≫ b) (hr : c ≫ r.hom = q ≫ e)
    (ha : Function.Exact (hom a).toLinearMap (hom z).toLinearMap)
    (hb : Function.Exact (hom b).toLinearMap (hom d).toLinearMap)
    (hc : Function.Exact (hom z).toLinearMap (hom c).toLinearMap)
    (he : Function.Exact (hom d).toLinearMap (hom e).toLinearMap)
    (hi : Function.Injective (hom b).toLinearMap) : IsPullback p z d q := by
  have li := (isIso_iff_bijective l.hom).mp inferInstance
  have ri := (isIso_iff_bijective r.hom).mp inferInstance
  have : ReflectsLimit (cospan d q) forgetTypes :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  apply IsPullback.of_map forgetTypes h
  apply (Types.isPullback_iff ..).mpr
  refine ⟨(forgetTypes.map_comp _ _).symm.trans
    ((congrArg forgetTypes.map h).trans (forgetTypes.map_comp _ _)), ?_, ?_⟩
  · change ∀ x y : X, (hom p).toLinearMap x = (hom p).toLinearMap y ∧
      (hom z).toLinearMap x = (hom z).toLinearMap y → x = y
    rintro x y ⟨hp,hz⟩
    obtain ⟨v,hv⟩ := (ha (x - y)).mp (by rw [map_sub, hz, sub_self])
    have hv0 : v = 0 := by
      apply li.injective
      apply hi
      rw [← square_apply hl, hv, map_sub, hp, sub_self, map_zero, map_zero]
    rw [hv0, map_zero] at hv
    exact sub_eq_zero.mp hv.symm
  · change ∀ (y : Y) (v : Z), (hom d).toLinearMap y = (hom q).toLinearMap v →
      ∃ x : X, (hom p).toLinearMap x = y ∧ (hom z).toLinearMap x = v
    intro y v hy
    obtain ⟨x,hx⟩ := (hc v).mp (by
      apply ri.injective
      rw [square_apply hr, map_zero, ← hy]
      exact (he _).mpr ⟨y,rfl⟩)
    obtain ⟨w,hw⟩ := (hb (y - (hom p).toLinearMap x)).mp (by
      rw [map_sub, hy, square_apply h, hx, sub_self])
    obtain ⟨t,rfl⟩ := li.surjective w
    refine ⟨(hom a).toLinearMap t + x, ?_, ?_⟩
    · rw [map_add, square_apply hl, hw, sub_add_cancel]
    · rw [map_add, (ha _).mpr ⟨t,rfl⟩, zero_add, hx]

end StackMHS.MHSCat

namespace StackMHS.Betti

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {X Y Z E : SchFT K}

/-- The ith grade on cohomology in degree i. For proper schemes it is
the highest possible grade. -/
abbrev schemeTopGrade (X : SchFT K) := (grWeight i).obj (of (schemeMHS s i X))

/-- Pullback on the ith grade. -/
abbrev schemeTopPull (p : Y ⟶ X) : schemeTopGrade s i X ⟶ schemeTopGrade s i Y :=
  (grWeight i).map (ofHom (schemePull s i p))

@[simp] theorem schemeTopPull_id (X : SchFT K) :
    schemeTopPull s i (𝟙 X) = 𝟙 _ := by
  have h : ofHom (schemePull s i (𝟙 X)) = 𝟙 _ := singularPull_id s i X
  exact (congrArg (grWeight i).map h).trans ((grWeight i).map_id _)

theorem schemeTopPull_comp (u : Z ⟶ Y) (v : Y ⟶ X) :
    schemeTopPull s i (u ≫ v) = schemeTopPull s i v ≫ schemeTopPull s i u := by
  have h : ofHom (schemePull s i (u ≫ v)) =
      ofHom (schemePull s i v) ≫ ofHom (schemePull s i u) := singularPull_comp s i u v
  exact (congrArg (grWeight i).map h).trans ((grWeight i).map_comp _ _)

/-- The ith grade takes an excision square with proper exceptional locus
to a pullback. No condition is needed on the singularities of any term. -/
theorem schemeTopPull_isPullback [IsProper E.π]
    (p : Y ⟶ X) (z : Z ⟶ X) (d : E ⟶ Y) (q : E ⟶ Z)
    (he : IsExcision z.hom p.hom) (hp : IsPullback q.hom d.hom z.hom p.hom)
    (h : q ≫ z = d ≫ p) :
    IsPullback (schemeTopPull s i p) (schemeTopPull s i z)
      (schemeTopPull s i d) (schemeTopPull s i q) := by
  have e : schemeTopPull s i p ≫ schemeTopPull s i d =
      schemeTopPull s i z ≫ schemeTopPull s i q := by
    rw [← schemeTopPull_comp, ← schemeTopPull_comp, h]
  let a := ofHom (relativeProjection s i z)
  let b := ofHom (relativeProjection s i d)
  let c := ofHom (relativeDelta s i z (j := i + 1) rfl)
  let k := ofHom (relativeDelta s i d (j := i + 1) rfl)
  let l := relativeExcisionIso s i d z p q he hp h
  let r := relativeExcisionIso s (i + 1) d z p q he hp h
  have hl : a ≫ ofHom (schemePull s i p) = l.hom ≫ b :=
    (relativeProjection_natural s i d z p q h).symm
  have hr : c ≫ r.hom = ofHom (schemePull s i q) ≫ k :=
    relativeDelta_natural s i d z p q h rfl
  refine pullback_of_exact_rows e ((grWeight i).map a) ((grWeight i).map b)
    ((grWeight i).map c) ((grWeight i).map k) ((grWeight i).mapIso l)
    ((grWeight i).mapIso r) ?_ ?_
    (MHS.Hom.grWeight_exact _ _ (relative_exact s i z rfl).1 i)
    (MHS.Hom.grWeight_exact _ _ (relative_exact s i d rfl).1 i)
    (MHS.Hom.grWeight_exact _ _ (relative_exact s i z rfl).2.1 i)
    (MHS.Hom.grWeight_exact _ _ (relative_exact s i d rfl).2.1 i)
    (relativeProjection_grWeight_injective s i d)
  · exact ((grWeight i).map_comp _ _).symm.trans
      ((congrArg (grWeight i).map hl).trans ((grWeight i).map_comp _ _))
  · exact ((grWeight i).map_comp _ _).symm.trans
      ((congrArg (grWeight i).map hr).trans ((grWeight i).map_comp _ _))

/-- A proper modification of a proper scheme computes its highest grade
by the fiber product on the modification and the center, over the
exceptional locus with its full scheme structure. -/
theorem properExcision_top_isPullback [IsProper X.π]
    (p : Y ⟶ X) (z : Z ⟶ X) (he : IsProperExcision z.hom p.hom) :
    IsPullback (schemeTopPull s i p) (schemeTopPull s i z)
      (schemeTopPull s i (pullback.snd z p)) (schemeTopPull s i (pullback.fst z p)) := by
  have : IsClosedImmersion (pullback.snd z p).hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (SFT.pullback_hom z p) he.closed
  have := he.proper
  have : IsProper (pullback z p).π := by
    rw [← (pullback.snd z p).over, ← p.over]
    infer_instance
  exact schemeTopPull_isPullback s i p z _ _ (.inl he) (SFT.pullback_hom z p) pullback.condition

end StackMHS.Betti
