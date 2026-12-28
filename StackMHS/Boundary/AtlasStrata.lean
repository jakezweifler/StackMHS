module

public import StackMHS.Boundary.AtlasCoefficientsDistinct
public import StackMHS.Hodge.EtaleSimplicialSmooth
public import StackMHS.Geometry.GroupoidLevels

/-!
# Geometry of the ordered distinct strata

In all arities the ordered open is Cartesian over the ambient nerve and
finite unramified in each atlas simplex. The empty tuple gives the ambient
itself. Positive arities are smooth over a perfect field by normal crossings.
For a smooth ambient atlas this proves positive-degree weight-zero vanishing
on every simplicial stratum, independently of projectivity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

open Betti Descent.Groupoid Ordered

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

theorem distinct_low_top (n : ℕ) [Subsingleton (Fin n)] (i : SimplexCategoryᵒᵖ) :
    A.pieceOpen n none i = ⊤ :=
  top_unique fun _ _ k l h => (h (Subsingleton.elim k l)).elim

theorem distinctIncl_isIso (n : ℕ) [Subsingleton (Fin n)] : IsIso (A.distinctIncl n) := by
  have (i : SimplexCategoryᵒᵖ) : IsIso ((A.distinctIncl n).app i) := by
    have : IsIso ((A.distinctIncl n).app i).hom :=
      isIso_of_isOpenImmersion_of_opensRange_eq_top (A.pieceOpen n none i).ι
        ((Scheme.Opens.opensRange_ι _).trans (A.distinct_low_top n i))
    exact SFT.isIso_of_hom _
  exact NatIso.isIso_of_isIso_app _

scoped instance distinctIncl_zero : IsIso (A.distinctIncl 0) := A.distinctIncl_isIso 0

/-- The empty tuple of branches gives the actual ambient nerve. -/
def distinctZeroIso : A.distinctLevel 0 ≅ A.ambient := asIso (A.distinctIncl 0)

@[simp] theorem distinctZeroIso_hom :
    A.distinctZeroIso.hom = A.distinctIncl 0 := rfl

/-- The common point map, with or without repetitions. -/
abbrev fullToAmbient (n : ℕ) : A.fullLevel n ⟶ A.ambient :=
  A.fullPull (Fin.elim0 : Fin 0 → Fin n)

abbrev distinctToAmbient (n : ℕ) : A.distinctLevel n ⟶ A.ambient :=
  A.distinctIncl n ≫ A.fullToAmbient n

@[simp] theorem distinctToAmbient_zero : A.distinctToAmbient 0 = A.distinctIncl 0 :=
  Category.comp_id _

@[reassoc (attr := simp)] theorem distinctPull_toAmbient {m n : ℕ} (ι : Fin m ↪ Fin n) :
    A.distinctPull ι ≫ A.distinctToAmbient m = A.distinctToAmbient n := by
  rw [distinctToAmbient, distinctPull_incl_assoc, fullToAmbient, fullPull_comp]
  have e : (ι ∘ (Fin.elim0 : Fin 0 → Fin m)) = Fin.elim0 := Subsingleton.elim _ _
  rw [e]

theorem fullToAmbient_cartesian (n : ℕ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((A.fullToAmbient n).app i) ((A.fullLevel n).map f)
      (A.ambient.map f) ((A.fullToAmbient n).app j) := by
  cases n with
  | zero =>
    change IsPullback (𝟙 _) (A.ambient.map f) (A.ambient.map f) (𝟙 _)
    exact IsPullback.of_id_fst
  | succ n => exact A.toAmbient_cartesian (op ⦋n⦌) f

private theorem openSquare {X Y : SchFT K} (f : X ⟶ Y)
    (U : X.X.Opens) (V : Y.X.Opens) (h : U = f.hom ⁻¹ᵁ V) :
    IsPullback (X.openImm U) (f.openSub U V h.le) f (Y.openImm V) := by
  subst U
  exact SFT.isPullback_of_hom (f.isPullback_openSub V).flip

theorem distinctIncl_cartesian (n : ℕ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((A.distinctIncl n).app i) ((A.distinctLevel n).map f)
      ((A.fullLevel n).map f) ((A.distinctIncl n).app j) :=
  openSquare _ _ _ (A.pieceOpen_chart n none f)

/-- All the atlas squares of ordered distinct branches are Cartesian. -/
theorem distinct_cartesian (n : ℕ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((A.distinctToAmbient n).app i) ((A.distinctLevel n).map f)
      (A.ambient.map f) ((A.distinctToAmbient n).app j) :=
  (A.distinctIncl_cartesian n f).paste_horiz (A.fullToAmbient_cartesian n f)

theorem finite_distinct (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    IsFinite ((A.distinctToAmbient n).app i).hom := by
  have : IsFinite ((A.fullToAmbient n).app i).hom := by
    cases n with
    | zero => exact inferInstanceAs (IsFinite (𝟙 (A.ambient.obj i).X))
    | succ n => exact A.finite_toAmbient (op ⦋n⦌) i
  rw [distinctToAmbient, NatTrans.comp_app, SFT.comp_hom]
  infer_instance

theorem unramified_distinct (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Unramified ((A.distinctToAmbient n).app i).hom := by
  have : Unramified ((A.fullToAmbient n).app i).hom := by
    cases n with
    | zero => exact inferInstanceAs (Unramified (𝟙 (A.ambient.obj i).X))
    | succ n =>
      change Unramified ((A.toAmbient (op ⦋n⦌)).app i).hom
      rw [← powerIso_proj]
      exact MorphismProperty.comp_mem (@Unramified.{0}) _ _ inferInstance
        (unramified_fibrePowerProj (A.branchAt i) n.succ)
  rw [distinctToAmbient, NatTrans.comp_app, SFT.comp_hom]
  exact MorphismProperty.comp_mem (@Unramified.{0}) _ _ inferInstance inferInstance

theorem etale_distinct (n : ℕ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    Etale ((A.distinctLevel n).map f).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (A.distinct_cartesian n f)) (A.ambient_etale f)

theorem distinct_faces (n : ℕ) {p : ℕ} (i : Fin (p + 2)) :
    IsPullback ((A.distinctLevel n).δ i.succ) ((A.distinctLevel n).δ 0)
      ((A.distinctLevel n).δ 0) ((A.distinctLevel n).δ i) := by
  refine IsPullback.of_right ?_ ((A.distinctLevel n).δ_comp_δ (Fin.zero_le i))
    (A.distinct_cartesian n (SimplexCategory.δ (0 : Fin (p + 2))).op)
  unfold SimplicialObject.δ
  rw [(A.distinctToAmbient n).naturality, (A.distinctToAmbient n).naturality]
  exact (A.distinct_cartesian n _).paste_horiz (face_square A.groupoid i)

theorem smooth_distinct_succ [PerfectField K] (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Smooth ((A.distinctLevel (n + 1)).obj i).π := by
  have : Smooth ((A.fullLevel (n + 1)).obj i).π := A.smooth_resolution (op ⦋n⦌) i
  rw [← ((A.distinctIncl (n + 1)).app i).over]
  infer_instance

variable [Smooth A.groupoid.objects.hom]

theorem smooth_distinct [PerfectField K] (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Smooth ((A.distinctLevel n).obj i).π := by
  cases n with
  | succ n => exact A.smooth_distinct_succ n i
  | zero =>
    have : Smooth (objects A.groupoid).π := ‹Smooth A.groupoid.objects.hom›
    have : Smooth (source A.groupoid).hom := by
      have : Etale (source A.groupoid).hom := A.etaleSource
      infer_instance
    have : Smooth ((A.fullLevel 0).obj i).π := level_smooth A.groupoid i.unop.len
    rw [← ((A.distinctIncl 0).app i).over]
    infer_instance

/-- Positive-degree weight zero vanishes on the actual ordered distinct
simplicial strata, including arity zero. -/
theorem distinct_vanish (s : K →+* ℂ) (n q : ℕ) (hq : 0 < q) :
    (simplicialMHS s q (A.distinctLevel n)).W 0 = ⊥ := by
  have : CharZero K := s.charZero
  have : Smooth ((A.distinctLevel n) _⦋0⦌).π := A.smooth_distinct _ _
  have : Etale ((A.distinctLevel n).δ (0 : Fin 2)).hom :=
    A.etale_distinct n (SimplexCategory.δ (0 : Fin 2)).op
  have : Etale ((A.distinctLevel n).δ (1 : Fin 2)).hom :=
    A.etale_distinct n (SimplexCategory.δ (1 : Fin 2)).op
  exact EtaleSimplicial.weightZero_of_smooth s (A.distinctLevel n) (A.distinct_faces n) q hq

end StackMHS.Boundary.NCAtlas
