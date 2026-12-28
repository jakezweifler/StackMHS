module

public import StackMHS.Boundary.AtlasPowers

/-!
# The first two atlas levels of the resolution

The nerve construction comes with isomorphisms in degrees zero and one.
Here we transport these to ordered tuples and identify the two face
maps with the given source and target, including their branch maps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Divisors
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

open Ordered Descent.Groupoid

section Comparison
variable {X Y P Q : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {D : X.IdealSheafData} {E : Y.IdealSheafData}
  {U V : Scheme.{0}} {u : U ⟶ P} {v : V ⟶ Q}
  {a : X ⟶ P} {b : P ⟶ Y} {c : X ⟶ Q} {d : Q ⟶ Y}
  {a' : divisorNormalizationScheme D ⟶ U} {b' : U ⟶ divisorNormalizationScheme E}
  {c' : divisorNormalizationScheme D ⟶ V} {d' : V ⟶ divisorNormalizationScheme E}

private theorem commute_powers [Etale a] [Etale b]
    (ha : IsPullback (normalizationToAmbient D) a' a u)
    (hb : IsPullback u b' b (normalizationToAmbient E))
    (hc : IsPullback (normalizationToAmbient D) c' c v)
    (hd : IsPullback v d' d (normalizationToAmbient E))
    (e : D = E.comap (a ≫ b)) (w : a ≫ b = c ≫ d) (n : ℕ) :
    fibrePowerBaseChangeMap ha (n+1) ≫ fibrePowerBaseChangeMap hb (n+1) =
      fibrePowerBaseChangeMap hc (n+1) ≫ fibrePowerBaseChangeMap hd (n+1) := by
  have t : a' ≫ b' = c' ≫ d' := by
    apply normalization_ext (a ≫ b) E e
    · rw [Category.assoc, ← hb.w, ← Category.assoc, ← ha.w, Category.assoc]
    · rw [Category.assoc, ← hd.w, ← Category.assoc, ← hc.w, Category.assoc, w]
  apply powerExtSucc
  intro k
  rw [Category.assoc, Category.assoc, fibrePowerBaseChangeMap_comp_leg,
    fibrePowerBaseChangeMap_comp_leg, ← Category.assoc, ← Category.assoc,
    fibrePowerBaseChangeMap_comp_leg, fibrePowerBaseChangeMap_comp_leg,
    Category.assoc, Category.assoc, t]

end Comparison

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

theorem ideal_objects : A.ideal (op ⦋0⦌) = A.divisor.comap (objectsIso A.groupoid).hom.hom := by
  unfold ideal
  rw [chart_zero]

theorem ideal_arrows : A.ideal (op ⦋1⦌) =
    A.overlapDivisor.comap (arrowsIso A.groupoid).hom.hom := by
  unfold ideal
  rw [A.comap_chart (1 : Fin 2), chart_source, SFT.comp_hom, Scheme.IdealSheafData.comap_comp]
  rfl

theorem objectsSquare : IsPullback (A.branchAt (op ⦋0⦌))
    (liftBranch (objectsIso A.groupoid).hom.hom A.divisor A.ideal_objects)
    (objectsIso A.groupoid).hom.hom A.branchMap :=
  liftBranch_square _ _ _

theorem arrowsSquare : IsPullback (A.branchAt (op ⦋1⦌))
    (liftBranch (arrowsIso A.groupoid).hom.hom A.overlapDivisor A.ideal_arrows)
    (arrowsIso A.groupoid).hom.hom A.overlapMap :=
  liftBranch_square _ _ _

/-- The degree-zero chart for a nonempty branch tuple. -/
def objectsPower (p : SimplexCategoryᵒᵖ) :
    ((A.resolution.obj p) _⦋0⦌).X ≅ fibrePower A.branchMap (p.unop.len+1) :=
  have := (isPullback_fibrePowerBaseChangeMap A.objectsSquare (p.unop.len+1)).isIso_snd_of_isIso
  A.powerIso p (op ⦋0⦌) ≪≫ asIso (fibrePowerBaseChangeMap A.objectsSquare (p.unop.len+1))

/-- The degree-one overlap for a nonempty branch tuple. -/
def arrowsPower (p : SimplexCategoryᵒᵖ) :
    ((A.resolution.obj p) _⦋1⦌).X ≅ fibrePower A.overlapMap (p.unop.len+1) :=
  have := (isPullback_fibrePowerBaseChangeMap A.arrowsSquare (p.unop.len+1)).isIso_snd_of_isIso
  A.powerIso p (op ⦋1⦌) ≪≫ asIso (fibrePowerBaseChangeMap A.arrowsSquare (p.unop.len+1))

theorem objectsPower_map {p q : SimplexCategoryᵒᵖ} (f : p ⟶ q) :
    ((A.resolution.map f).app (op ⦋0⦌)).hom ≫ (A.objectsPower q).hom =
      (A.objectsPower p).hom ≫ powerMap A.branchMap f.unop.toOrderHom := by
  simp only [objectsPower, Iso.trans_hom, asIso_hom, Category.assoc, powerIso_map_assoc,
    powerMap_baseChange]

theorem objectsPower_proj (p : SimplexCategoryᵒᵖ) :
    (A.objectsPower p).hom ≫ fibrePowerProj A.branchMap (p.unop.len+1) =
      ((A.toAmbient p).app (op ⦋0⦌)).hom ≫ (objectsIso A.groupoid).hom.hom := by
  simp only [objectsPower, Iso.trans_hom, asIso_hom, Category.assoc,
    ← (isPullback_fibrePowerBaseChangeMap A.objectsSquare (p.unop.len+1)).w]
  exact A.powerIso_proj_assoc p (op ⦋0⦌) (objectsIso A.groupoid).hom.hom

theorem arrowsPower_source (p : SimplexCategoryᵒᵖ) :
    ((A.resolution.obj p).δ (0 : Fin 2)).hom ≫ (A.objectsPower p).hom =
      (A.arrowsPower p).hom ≫ fibrePowerBaseChangeMap A.sourceSquare (p.unop.len+1) := by
  simp only [objectsPower, arrowsPower, SimplicialObject.δ, Iso.trans_hom,
    asIso_hom, Category.assoc, powerIso_chart_assoc]
  congr 1
  refine commute_powers _ _ _ _ ?_ ?_ _
  · rw [Scheme.IdealSheafData.comap_comp, ← A.ideal_objects]
    exact A.comap_ideal _
  · exact congrArg SFT.Hom.hom (delta_source A.groupoid)

theorem arrowsPower_target (p : SimplexCategoryᵒᵖ) :
    ((A.resolution.obj p).δ (1 : Fin 2)).hom ≫ (A.objectsPower p).hom =
      (A.arrowsPower p).hom ≫ fibrePowerBaseChangeMap A.targetSquare (p.unop.len+1) := by
  simp only [objectsPower, arrowsPower, SimplicialObject.δ, Iso.trans_hom,
    asIso_hom, Category.assoc, powerIso_chart_assoc]
  congr 1
  refine commute_powers _ _ _ _ ?_ ?_ _
  · rw [Scheme.IdealSheafData.comap_comp, ← A.ideal_objects]
    exact A.comap_ideal _
  · exact congrArg SFT.Hom.hom (delta_target A.groupoid)

end StackMHS.Boundary.NCAtlas
