/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Dual.lean, MHS section.
Replace matrix dotPerp by rational annihilators and canonical scalar extension.
Omit the torus and RSys comparison. Add exactness and biduality on arbitrary spaces.
-/
module

public import StackMHS.Hodge.DualBaseChange
public import StackMHS.Hodge.Isomorphism
public import StackMHS.Hodge.Twist

/-!
# Duality of rational mixed Hodge structures

The dual weight filtration annihilates the step one below the opposite index.
The dual Hodge filtration annihilates the step one above the opposite index.
Transport Deligne's complex splitting along the comparison of duals after extension
of scalars. See Deligne, *Théorie de Hodge II*, §2.3.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module OAI.NumberTheory.Transcendence.Groups

namespace StackMHS.MHS

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]

/-- The dual MHS on the rational linear dual, using the canonical complex pairing. -/
def dual (M : MHS V) : MHS (Dual ℚ V) where
  W n := (M.W (-1 - n)).dualAnnihilator
  F p := annihilatorℂ (M.F (1 - p))
  opposed := by
    simp only [baseChange_dualAnnihilator, conjSub_annihilatorℂ]
    exact M.opposed.dual.orderIso (Submodule.orderIsoMapComap (dualBaseChange V)).symm

@[simp] theorem dual_W (M : MHS V) (n : ℤ) :
    M.dual.W n = (M.W (-1 - n)).dualAnnihilator := rfl

@[simp] theorem dual_Wℂ (M : MHS V) (n : ℤ) :
    M.dual.Wℂ n = annihilatorℂ (M.Wℂ (-1 - n)) :=
  baseChange_dualAnnihilator _

@[simp] theorem dual_F (M : MHS V) (p : ℤ) :
    M.dual.F p = annihilatorℂ (M.F (1 - p)) := rfl

@[simp] theorem dual_G (M : MHS V) (q : ℤ) :
    M.dual.G q = annihilatorℂ (M.G (1 - q)) :=
  conjSub_annihilatorℂ _

/-- The piece at bidegree `i` pairs only with the piece at `-i`. -/
theorem dual_piece (M : MHS V) (i : ℤ × ℤ) :
    delignePiece M.dual.Wℂ M.dual.F M.dual.G i =
      annihilatorℂ (DirectSum.part (delignePiece M.Wℂ M.F M.G) (· ≠ -i)) := by
  have h := congrArg (Submodule.orderIsoMapComap (dualBaseChange V)).symm
    (M.opposed.dual_piece i)
  rw [orderIso_delignePiece] at h
  change delignePiece (fun n => M.dual.Wℂ n) M.dual.F (fun q => M.dual.G q) i = _
  simp only [dual_Wℂ, dual_G]
  exact h

theorem IsPure.dual {M : MHS V} {w : ℤ} (h : M.IsPure w) : M.dual.IsPure (-w) := by
  constructor
  · intro i hi
    rw [dual_W, h.above _ (by omega), Submodule.dualAnnihilator_top]
  · intro i hi
    rw [dual_W, h.below _ (by omega), Submodule.dualAnnihilator_bot]

@[simp] theorem isPure_dual_iff {M : MHS V} {w : ℤ} :
    M.dual.IsPure w ↔ M.IsPure (-w) := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa using h.above (-1 - i) (by omega)
    · intro i hi
      simpa using h.below (-1 - i) (by omega)
  · intro h
    simpa only [neg_neg] using h.dual

/-- Duality reverses a Tate twist. -/
@[simp] theorem dual_twist (M : MHS V) (m : ℤ) :
    (M.twist m).dual = M.dual.twist (-m) := by
  apply MHS.ext <;> funext i <;> simp only [dual_W, dual_F, twist_W, twist_F]
  · rw [show -1 - i + 2 * m = -1 - (i + 2 * -m) by omega]
  · rw [show 1 - i + m = 1 - (i + -m) by omega]

@[simp] theorem dual_tateSpace (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (m : ℤ) :
    (tateSpace V m).dual = tateSpace (Dual ℚ V) (-m) := by
  apply MHS.ext <;> funext i <;> simp only [dual_W, dual_F, tateSpace] <;>
    split_ifs <;> first | omega | simp

@[simp] theorem dual_tate (m : ℤ) : (tate m).dual = tateSpace (Dual ℚ ℚ) (-m) :=
  dual_tateSpace ℚ m

/-- The canonical identification of the dual of ℚ(m) with ℚ(−m). -/
def dualTateToTate (m : ℤ) : Hom (tate m).dual (tate (-m)) where
  toLinearMap := (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).toLinearMap
  mapW i := by rw [dual_tate]; exact (tateMap (-m) _).mapW i
  mapF p := by rw [dual_tate]; exact (tateMap (-m) _).mapF p

@[simp] theorem dualTateToTate_apply (m : ℤ) (φ : Dual ℚ ℚ) :
    dualTateToTate m φ = φ 1 := rfl

theorem dualTateToTate_bijective (m : ℤ) :
    Function.Bijective (dualTateToTate m).toLinearMap :=
  (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).bijective

namespace Hom

variable {M : MHS U} {N : MHS V} {P : MHS Z}

/-- The transpose of a morphism respects both dual filtrations. -/
def dual (f : Hom M N) : Hom N.dual M.dual where
  toLinearMap := f.toLinearMap.dualMap
  mapW n := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
      (Submodule.mem_dualAnnihilator _).mp hφ _ (f.mapW _ ⟨x, hx, rfl⟩)
  mapF p := by
    rintro _ ⟨φ, hφ, rfl⟩
    apply mem_annihilatorℂ.mpr
    intro x hx
    rw [dualBaseChange_natural]
    exact (mem_annihilatorℂ.mp hφ) _ (f.mapF _ ⟨x, hx, rfl⟩)

@[simp] theorem dual_toLinearMap (f : Hom M N) :
    f.dual.toLinearMap = f.toLinearMap.dualMap := rfl

@[simp] theorem dual_apply (f : Hom M N) (φ : Dual ℚ V) (x : U) :
    f.dual φ x = φ (f x) := rfl

@[simp] theorem dual_id (M : MHS U) : (id M).dual = id M.dual := by
  apply Hom.ext
  rfl

@[simp] theorem dual_comp (g : Hom N P) (f : Hom M N) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply Hom.ext
  rfl

/-- Dualization preserves exactness and reverses arrows. -/
theorem dual_exact (f : Hom M N) (g : Hom N P)
    (he : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact g.dual.toLinearMap f.dual.toLinearMap := by
  rw [LinearMap.exact_iff, dual_toLinearMap, dual_toLinearMap,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, he.linearMap_ker_eq]

theorem dual_shortExact (f : Hom M N) (g : Hom N P) (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) (hs : Function.Surjective g.toLinearMap) :
    Function.Injective g.dual.toLinearMap ∧ Function.Exact g.dual.toLinearMap f.dual.toLinearMap ∧
      Function.Surjective f.dual.toLinearMap :=
  ⟨LinearMap.dualMap_injective_of_surjective hs, f.dual_exact g he,
    LinearMap.dualMap_surjective_of_injective hi⟩

end Hom

/-- Evaluation gives a morphism to the double dual. Its inverse is filtered by strictness. -/
def toDoubleDual (M : MHS V) : Hom M M.dual.dual where
  toLinearMap := Dual.eval ℚ V
  mapW n := by
    rw [dual_W, dual_W, sub_sub_cancel]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun φ hφ =>
      (Submodule.mem_dualAnnihilator _).mp hφ x hx
  mapF p := by
    rw [dual_F, dual_F, sub_sub_cancel]
    rintro _ ⟨x, hx, rfl⟩
    apply mem_annihilatorℂ.mpr
    intro φ hφ
    rw [dualBaseChange_eval]
    exact mem_annihilatorℂ.mp hφ x hx

@[simp] theorem toDoubleDual_toLinearMap (M : MHS V) :
    M.toDoubleDual.toLinearMap = Dual.eval ℚ V := rfl

@[simp] theorem toDoubleDual_apply (M : MHS V) (x : V) (φ : Dual ℚ V) :
    M.toDoubleDual x φ = φ x := rfl

theorem toDoubleDual_bijective (M : MHS V) : Function.Bijective M.toDoubleDual.toLinearMap :=
  (Module.evalEquiv ℚ V).bijective

/-- Inverse to evaluation on the double dual, as a morphism of MHS. -/
def fromDoubleDual (M : MHS V) : Hom M.dual.dual M :=
  M.toDoubleDual.inverse M.toDoubleDual_bijective

@[simp] theorem fromDoubleDual_comp (M : MHS V) :
    M.fromDoubleDual.comp M.toDoubleDual = Hom.id M :=
  M.toDoubleDual.inverse_comp _

@[simp] theorem toDoubleDual_comp (M : MHS V) :
    M.toDoubleDual.comp M.fromDoubleDual = Hom.id M.dual.dual :=
  M.toDoubleDual.comp_inverse _

theorem toDoubleDual_natural {M : MHS U} {N : MHS V} (f : Hom M N) :
    f.dual.dual.comp M.toDoubleDual = N.toDoubleDual.comp f := by
  apply Hom.ext
  rfl

@[simp] theorem dual_toDoubleDual_comp (M : MHS V) :
    M.toDoubleDual.dual.comp M.dual.toDoubleDual = Hom.id M.dual := by
  apply Hom.ext
  rfl

end StackMHS.MHS
