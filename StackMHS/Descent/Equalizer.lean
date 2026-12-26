module

public import StackMHS.Descent.SimplicialBetti

/-!
# Degree-zero cohomology of a simplicial object

The first two levels suffice in degree zero. Their formal complex is the cone
of the difference of the two face maps. The cohomology exact sequence of this
cone identifies degree-zero total cohomology with the equalizer of the two
face pullbacks, since singular cohomology vanishes below zero.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

universe v u

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C]

/-- The arrow of single cells whose cone forms the first two levels. -/
def faceDifference (X : SimplicialObject C) :
    Cell.single (X _⦋1⦌) ⟶ Cell.single (X _⦋0⦌) :=
  Cell.singleZ (boundary X 1 0)

theorem faceDifference_eq (X : SimplicialObject C) :
    faceDifference X =
      Cell.singleMap (X.δ (0 : Fin 2)) - Cell.singleMap (X.δ (1 : Fin 2)) := by
  rw [faceDifference, boundary_one, Cell.singleZ_sub, Cell.singleZ_of, Cell.singleZ_of]

/-- The source of a cone is in degree one and the target in degree zero. -/
def twoLevels : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 1) (fun _ => 0)
  invFun i := if i = 0 then .inr () else .inl ()
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit identification with the two-term complex. -/
def coneIso (X : SimplicialObject C) : Cell.cone (faceDifference X) ≅ obj 1 X :=
  Cell.diagIso twoLevels
    (fun i => by
      cases i
      · exact FreeAddCommGroup.of (𝟙 (X _⦋1⦌))
      · exact FreeAddCommGroup.of (𝟙 (X _⦋0⦌)))
    (fun i => by
      cases i
      · exact FreeAddCommGroup.of (𝟙 (X _⦋1⦌))
      · exact FreeAddCommGroup.of (𝟙 (X _⦋0⦌)))
    (fun i => by cases i <;> rfl)
    (fun i j => by
      cases i <;> cases j
      · change ZArrow.comp (FreeAddCommGroup.of (𝟙 (X _⦋1⦌))) (boundary X 1 1) =
          ZArrow.comp (- (0 : X _⦋1⦌ ⟶ℤ X _⦋1⦌)) (FreeAddCommGroup.of (𝟙 (X _⦋1⦌)))
        rw [ZArrow.id_comp, ZArrow.comp_id, boundary_zero X 1 1 (by decide), neg_zero]
      · exact (ZArrow.id_comp (boundary X 1 0)).trans (ZArrow.comp_id _).symm
      · exact (ZArrow.id_comp (boundary X 0 1)).trans
          ((boundary_zero X 0 1 (by decide)).trans (ZArrow.comp_id (0 : X _⦋0⦌ ⟶ℤ X _⦋1⦌)).symm)
      · exact (ZArrow.id_comp (boundary X 0 0)).trans
          ((boundary_zero X 0 0 (by decide)).trans (ZArrow.comp_id (0 : X _⦋0⦌ ⟶ℤ X _⦋0⦌)).symm))
    (fun i => by
      cases i
      · exact ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋1⦌)))
      · exact ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))))
    (fun i => by
      cases i
      · exact ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋1⦌)))
      · exact ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))))

theorem coneIso_hom_row (X : SimplicialObject C) :
    Cell.Hom.Row (coneIso X).hom (.inr ()) (0 : Fin 2)
      (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))) := by
  unfold coneIso
  exact Cell.diagIso_hom_row ..

/-- Restricting from the two-level complex to its first level is precisely
the map in the exact sequence of the cone. -/
theorem inCone_coneIso (X : SimplicialObject C) :
    Cell.inCone (faceDifference X) ≫ (coneIso X).hom =
      (zeroIso X).hom ≫ incl X (show 0 ≤ 1 by decide) := by
  apply Cell.Hom.ext
  intro i j
  cases i
  have h := (zeroIso_hom_row X).comp (incl_spot X (show 0 ≤ 1 by decide) 0).toRow
  erw [ZArrow.id_comp] at h
  rw [Cell.inCone_comp_f]
  rw [(coneIso_hom_row X).entry, h.entry]
  rfl

end StackMHS.Descent.SimplicialCell

namespace StackMHS.Descent.SimplicialBetti

open SimplicialCell hiding pullH

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R]
    (X : SimplicialObject C)

/-- The equalizer of the two pullbacks to simplicial degree one. -/
def faceEqualizer : Submodule R (cohom R (F.obj (X _⦋0⦌)) 0) :=
  LinearMap.ker (pullH R (F.map (X.δ (0 : Fin 2))).hom 0 -
    pullH R (F.map (X.δ (1 : Fin 2))).hom 0)

theorem mem_faceEqualizer (x : cohom R (F.obj (X _⦋0⦌)) 0) :
    x ∈ faceEqualizer F R X ↔
      pullH R (F.map (X.δ (0 : Fin 2))).hom 0 x =
      pullH R (F.map (X.δ (1 : Fin 2))).hom 0 x := by
  rw [faceEqualizer, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- Restriction of a degree-zero class to the object in simplicial degree zero. -/
def restrictZero : HS F R X 0 →ₗ[R] cohom R (F.obj (X _⦋0⦌)) 0 :=
  (Cell.singleS F R 0 _).toLinearMap.comp
    (Cell.pullS F R 0 ((zeroIso X).hom ≫ incl X (show 0 ≤ 1 by decide)))

theorem restrictZero_injective : Function.Injective (restrictZero F R X) := by
  rw [restrictZero, Cell.pullS_comp]
  exact (Cell.singleS F R 0 _).injective.comp <|
    (Cell.pullSIso F R 0 (zeroIso X)).injective.comp <|
      injective_pull_H (via F R) X (via_nonnegative F R X) (show 0 ≤ 1 by decide)
        (show (0 : ℤ) ≤ (0 : ℕ) + (0 : ℤ) by decide)

theorem restrictZero_cone (x : HS F R X 0) :
    restrictZero F R X x = Cell.singleS F R 0 _
      (Cell.pullS F R 0 (Cell.inCone (faceDifference X)) (Cell.pullSIso F R 0 (coneIso X) x)) := by
  erw [restrictZero, LinearMap.comp_apply, ← inCone_coneIso, Cell.pullS_comp_apply]
  rfl

theorem faceDifference_apply (x : (Cell.single (X _⦋0⦌)).HS F R 0) :
    Cell.singleS F R 0 _ (Cell.pullS F R 0 (faceDifference X) x) =
      pullH R (F.map (X.δ (0 : Fin 2))).hom 0 (Cell.singleS F R 0 _ x) -
      pullH R (F.map (X.δ (1 : Fin 2))).hom 0 (Cell.singleS F R 0 _ x) := by
  rw [faceDifference_eq, Cell.pullS_sub, LinearMap.sub_apply, map_sub,
    Cell.singleS_pullS, Cell.singleS_pullS]

/-- The cone exact sequence identifies the precise image of restriction. -/
theorem range_restrictZero : LinearMap.range (restrictZero F R X) = faceEqualizer F R X := by
  ext y
  obtain ⟨x, rfl⟩ := (Cell.singleS F R 0 _).surjective y
  rw [faceEqualizer, LinearMap.mem_ker, LinearMap.sub_apply, ← faceDifference_apply,
    LinearEquiv.map_eq_zero_iff, Cell.exact_pullS_pullS F R (faceDifference X) 0 x]
  constructor
  · rintro ⟨z, hz⟩
    rw [restrictZero_cone] at hz
    exact ⟨_, (Cell.singleS F R 0 _).injective hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (Cell.pullSIso F R 0 (coneIso X)).surjective z
    exact ⟨w, (restrictZero_cone F R X w).trans (congrArg (Cell.singleS F R 0 _) hz)⟩

/-- H⁰ of the full simplicial object, as the equalizer in the first two levels. -/
def equalizerEquiv : HS F R X 0 ≃ₗ[R] faceEqualizer F R X :=
  (LinearEquiv.ofInjective (restrictZero F R X) (restrictZero_injective F R X)).trans
    (LinearEquiv.ofEq _ _ (range_restrictZero F R X))

@[simp] theorem equalizerEquiv_apply (x : HS F R X 0) :
    (equalizerEquiv F R X x).val = restrictZero F R X x := rfl

/-- Naturality of the restriction map. -/
theorem restrictZero_natural {X Y : SimplicialObject C} (f : X ⟶ Y) (x : HS F R Y 0) :
    restrictZero F R X (pullS F R 0 f x) =
      pullH R (F.map (f.app (op ⦋0⦌))).hom 0 (restrictZero F R Y x) := by
  have e : ((zeroIso X).hom ≫ incl X (show 0 ≤ 1 by decide)) ≫ map 1 f =
      Cell.singleMap (f.app (op ⦋0⦌)) ≫
        ((zeroIso Y).hom ≫ incl Y (show 0 ≤ 1 by decide)) := by
    rw [Category.assoc, ← incl_natural, ← Category.assoc, zeroIso_natural, Category.assoc]
  change Cell.singleS F R 0 _
    (Cell.pullS F R 0 _ (Cell.pullS F R 0 (map 1 f) x)) = _
  erw [← Cell.pullS_comp_apply, e, Cell.pullS_comp_apply, Cell.singleS_pullS]
  rfl

end StackMHS.Descent.SimplicialBetti
