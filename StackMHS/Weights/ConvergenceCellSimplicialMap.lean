module

public import StackMHS.Weights.ConvergenceCellMap
public import StackMHS.Weights.ConvergenceCellSimplicial

/-!
# Maps of the finite simplicial spectral sequence

A morphism of simplicial schemes acts on the simplicial tower and hence the
whole spectral sequence with its convergence data. We identify the action
on E₁ with levelwise pullback, and on the abutment with the ordinary stable
pullback of simplicial cohomology.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

section General

open Cell

variable {C : Type*} [Category* C] {X Y : SimplicialObject C} (f : X ⟶ Y)

/-- Action on the single shifted cell of degree p. -/
abbrev layerMap (p : ℕ) : layer X p ⟶ layer Y p :=
  shiftMap (singleMap (f.app (op ⦋p⦌))) p

theorem projection_naturality (p : ℕ) :
    map p f ≫ projection Y p = projection X p ≫ layerMap f p := by
  have spot : (layerMap f p).Spot () () (FreeAddCommGroup.of (f.app (op ⦋p⦌))) :=
    ⟨⟨rfl, fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩
  apply Cell.Hom.ext
  intro i u
  cases u
  rw [(map_row p f i).comp_entry, spot.pre]
  change ZArrow.comp _ (ZArrow.delta (obj p Y).X i (Fin.last p)) =
    ZArrow.comp (ZArrow.delta (obj p X).X i (Fin.last p)) _
  by_cases h : i = Fin.last p
  · subst i
    simp
  · rw [ZArrow.delta_of_ne _ h, ZArrow.delta_of_ne _ h]
    simp

/-- Naturality of extension by zero to the cone in a commuting square. -/
theorem coneDesc_naturality {A B D A' B' D' : Cell C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {u : A ⟶ B} {u' : A' ⟶ B'}
    {v : B ⟶ D} {v' : B' ⟶ D'}
    (h : a ≫ u' = u ≫ b) (h' : b ≫ v' = v ≫ d)
    (w : u ≫ v = 0) (w' : u' ≫ v' = 0) :
    coneMap u u' a b h ≫ coneDesc u' v' w' = coneDesc u v w ≫ d := by
  ext (i|i) j <;> simp [comp_f, Fintype.sum_sum_type]
  exact congrArg (fun k => k.f i j) h'

theorem pieceProjection_naturality (p : ℕ) :
    coneMap _ _ _ _ (inc_naturality f (Nat.le_succ p)) ≫ pieceProjection Y p =
      pieceProjection X p ≫ layerMap f p :=
  coneDesc_naturality (inc_naturality f (Nat.le_succ p))
    (projection_naturality f p) _ _

theorem indexedProjection_naturality {i j : ℕ} (h : i ≤ j)
    (p : ℕ) (hi : i = p) (hj : j = p + 1) :
    coneMap _ _ _ _ (inc_naturality f h) ≫ indexedProjection Y h p hi hj =
      indexedProjection X h p hi hj ≫ layerMap f p := by
  subst i j
  exact pieceProjection_naturality f p

/-- Map of the reversed tower. -/
abbrev towerMap (l : ℕ) : tower l Y ⟶ tower l X :=
  (towerFunctor C l).map (Quiver.Hom.op f)

end General

variable {K : Type} [Field K] {l n : ℕ} (s : K →+* ℂ)
  {X Y : SimplicialObject (SchFT K)} (f : X ⟶ Y)

theorem columnProjection_naturality (p : ℕ) (hp : p < l) :
    CellTower.gradedMap (towerMap f l) p ≫ columnProjection Y p hp =
      columnProjection X p hp ≫ layerMap f p :=
  indexedProjection_naturality f (count_antitone (leOfHom (FiniteTower.columnArrow l p)))
    p (count_cut p hp.le) (count_next p hp)

variable [Geo.Mixed]

/-- The map on spectral sequences. -/
abbrev sequenceMap (l : ℕ) : sequence s Y l ⟶ sequence s X l :=
  CellTower.sequenceMap s (towerMap f (l + 1)) (supported s Y _) (supported s X _)

/-- Filtered convergence is compatible with the actual simplicial Betti pullback. -/
def abutmentMap (h : n < l) : (abutment s Y h).Hom (abutment s X h) :=
  let e := truncationIso s (n : ℤ) (n := l) (by omega)
  (CellTower.abutmentMap s (towerMap f (l + 1)) (supported s Y _) (supported s X _)
    (startsAcyclic s Y _) (startsAcyclic s X _) n).transport
      (e.app (op Y)) (e.app (op X)) ((simplicialFunctor s n).map (Quiver.Hom.op f))
      (e.hom.naturality (Quiver.Hom.op f))

omit [Geo.Mixed] in
private theorem inverse_square {D : Type*} [Category* D] {A B C E : D}
    (u : A ≅ B) (v : C ≅ E) (f : A ⟶ C) (g : B ⟶ E)
    (h : u.inv ≫ f = g ≫ v.inv) : f ≫ v.hom = u.hom ≫ g := by
  rw [← cancel_epi u.inv, Iso.inv_hom_id_assoc, ← Category.assoc, h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem layerIso_naturality (p : ℕ) (hp : p < l) (m : ℤ) :
    MHSCat.ofHom (cellPull s m (CellTower.gradedMap (towerMap f l) p)) ≫
        (layerIso s X p hp m).hom =
      (layerIso s Y p hp m).hom ≫ (cellFunctor s m).map (layerMap f p).op := by
  refine inverse_square (layerIso s Y p hp m) (layerIso s X p hp m) _ _ ?_
  let F := cellFunctor s m
  change F.map (columnProjection Y p hp).op ≫ F.map (CellTower.gradedMap (towerMap f l) p).op =
    F.map (layerMap f p).op ≫ F.map (columnProjection X p hp).op
  erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, columnProjection_naturality]

@[reassoc]
theorem levelIso_naturality (p q : ℕ) (hp : p < l) :
    MHSCat.ofHom (cellPull s (p + q) (CellTower.gradedMap (towerMap f l) p)) ≫
        (levelIso s X p hp q).hom =
      (levelIso s Y p hp q).hom ≫ (schemeFunctor s q).map (f.app (op ⦋p⦌)).op := by
  erw [levelIso, levelIso, Iso.trans_hom, Iso.trans_hom, layerIso_naturality_assoc,
    Category.assoc ((layerIso s Y p hp (p + q)).hom)]
  exact congrArg (_ ≫ ·) ((cellShiftNatIso s (show (p : ℤ) + q = p + q from rfl)).hom.naturality
    (Cell.singleMap (f.app (op ⦋p⦌))).op)

@[reassoc]
theorem firstPageIso_naturality (p q : ℕ) (hp : p ≤ l) :
    ((sequenceMap s f l).hom 1).f (p, q) ≫ (firstPageIso s X p q hp).hom =
      (firstPageIso s Y p q hp).hom ≫ (schemeFunctor s q).map (f.app (op ⦋p⦌)).op := by
  erw [firstPageIso, firstPageIso, Iso.trans_hom, Iso.trans_hom, sequenceMap,
    CellTower.firstPageIso_naturality_assoc, levelIso_naturality, Category.assoc]

end StackMHS.Weights.SimplicialTower
