module

public import StackMHS.Descent.Stabilization
public import StackMHS.Betti.Basic
public import StackMHS.Betti.Cell.Vanish

/-!
# Betti cohomology of simplicial diagrams

Use actual singular cochains, which vanish in negative degrees. Thus degree a
of the total cohomology is computed on levels 0 through max(0,a+1). We prove
the natural comparison with every longer truncation, and specialize to the
complex points of finite type schemes. Finiteness and extension of rational
coefficients follow from the corresponding finite formal complex theorems.

These constructions concern the given diagram. Identifying its cohomology
with that of a stack still requires cohomological descent.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

universe v u

namespace StackMHS.Descent.SimplicialBetti

variable {n m : ℕ} {a : ℤ}

section Singular

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0})
    (R : Type) [Ring R] {X Y Z : SimplicialObject C}

/-- Singular cohomology of a simplicial diagram of spaces, allowing
a realization functor from any category. -/
abbrev HS (X : SimplicialObject C) (a : ℤ) : AddCommGrpCat.{0} :=
  (obj (stableLevel 0 a) X).HS F R a

/-- The nonnegative-degree bound holds for the actual singular cochain complex. -/
theorem via_nonnegative (X : SimplicialObject C) (j : ℕ) :
    ((via F R).obj (op (X _⦋j⦌))).IsGE 0 :=
  OAI.NumberTheory.Transcendence.Betti.isGE

/-- Restriction on finite singular cochains is a quasi-isomorphism through n−1. -/
theorem qisoLE_singular (X : SimplicialObject C) (h : n ≤ m) :
    (Cell.pull (via F R) (incl X h)).QisoLE ((n : ℤ) - 1) := by
  simpa only [add_zero] using qisoLE_pull (via F R) X (via_nonnegative F R X) h

/-- The linear map induced by a simplicial map. -/
def pullS (a : ℤ) (f : X ⟶ Y) : HS F R Y a →ₗ[R] HS F R X a :=
  Cell.pullS F R a (map (stableLevel 0 a) f)

@[simp] theorem pullS_id (X : SimplicialObject C) (a : ℤ) :
    pullS F R a (𝟙 X) = LinearMap.id := by
  rw [pullS, map_id, Cell.pullS_id]

@[simp] theorem pullS_comp (a : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullS F R a (f ≫ g) = (pullS F R a f).comp (pullS F R a g) := by
  rw [pullS, map_comp, Cell.pullS_comp]
  rfl

/-- Any cutoff strictly greater than the cohomological degree computes
the same group, by the natural restriction map. -/
def compareS (X : SimplicialObject C) (ha : a < (n : ℤ)) :
    (obj n X).HS F R a ≃ₗ[R] HS F R X a :=
  stableLinearEquiv (via F R) X (via_nonnegative F R X) R (by omega)

theorem compareS_apply (X : SimplicialObject C) (ha : a < (n : ℤ)) (x : (obj n X).HS F R a) :
    compareS F R X ha x =
      Cell.pullS F R a (incl X (show stableLevel 0 a ≤ n from stableLevel_le.mpr (by omega))) x :=
  rfl

theorem compareS_natural (ha : a < (n : ℤ)) (f : X ⟶ Y) (y : (obj n Y).HS F R a) :
    pullS F R a f (compareS F R Y ha y) =
      compareS F R X ha (Cell.pullS F R a (map n f) y) :=
  stableEquiv_natural (via F R) (via_nonnegative F R X) (via_nonnegative F R Y)
    (show a < (n : ℤ) + 0 by omega) f y

theorem compareS_trans (X : SimplicialObject C) (h : n ≤ m) (ha : a < (n : ℤ))
    (x : (obj m X).HS F R a) :
    compareS F R X ha (Cell.pullS F R a (incl X h) x) =
      compareS F R X (show a < (m : ℤ) by omega) x :=
  stableEquiv_trans (via F R) X (via_nonnegative F R X) h
    (show a < (n : ℤ) + 0 by omega) x

/-- Singular cohomology as a contravariant module-valued functor. -/
def singularFunctor (a : ℤ) : (SimplicialObject C)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj X := ModuleCat.of R (HS F R X.unop a)
  map f := ModuleCat.ofHom (pullS F R a f.unop)
  map_id X := ModuleCat.hom_ext (pullS_id F R X.unop a)
  map_comp f g := ModuleCat.hom_ext (pullS_comp F R a g.unop f.unop)

/-- Total cochains remain concentrated in nonnegative degrees. -/
theorem CS_nonnegative (X : SimplicialObject C) (n : ℕ) :
    ((obj n X).CS F R).IsGE 0 := by
  apply Cell.coh_isGE
  intro i j hj
  change j < 0 - (i.val : ℤ) at hj
  exact via_nonnegative F R X i.val j (by omega)

theorem HS_vanish_negative (X : SimplicialObject C) (ha : a < 0) :
    Subsingleton (HS F R X a) := by
  let := CS_nonnegative F R X (stableLevel 0 a) a ha
  infer_instance

end Singular

section Schemes

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R]
  {X Y : SimplicialObject (SFT S)}

/-- Betti cohomology at a complex point s of the base, for a simplicial
diagram in the finite type scheme category used by the Betti library. -/
abbrev HB (X : SimplicialObject (SFT S)) (a : ℤ) : AddCommGrpCat.{0} :=
  HS (SFT.anFunctor s) R X a

/-- Pullback on Betti cohomology. -/
abbrev pullB (a : ℤ) (f : X ⟶ Y) : HB s R Y a →ₗ[R] HB s R X a :=
  pullS (SFT.anFunctor s) R a f

/-- Stable comparison for any sufficiently long truncation of a simplicial scheme. -/
abbrev compareB (X : SimplicialObject (SFT S)) (ha : a < (n : ℤ)) :
    (obj n X).HB s R a ≃ₗ[R] HB s R X a :=
  compareS (SFT.anFunctor s) R X ha

/-- Finite-dimensional rational Betti cohomology of a simplicial diagram of schemes. -/
theorem finite_HB (X : SimplicialObject (SFT S)) (a : ℤ) :
    Module.Finite ℚ (HB s ℚ X a) :=
  StackMHS.Betti.finite_HB (obj (stableLevel 0 a) X) s a

/-- Coefficient extension from ℚ to ℂ. -/
abbrev castB (X : SimplicialObject (SFT S)) (a : ℤ) : HB s ℚ X a →ₗ[ℚ] HB s ℂ X a :=
  (obj (stableLevel 0 a) X).castB s a ℚ ℂ

theorem isBaseChange_HB (X : SimplicialObject (SFT S)) (a : ℤ) :
    IsBaseChange ℂ (castB s X a) :=
  StackMHS.Betti.isBaseChange_HB (obj (stableLevel 0 a) X) s a

open scoped TensorProduct in
/-- The genuine scalar comparison between rational and complex cohomology. -/
def complexification (X : SimplicialObject (SFT S)) (a : ℤ) :
    ℂ ⊗[ℚ] HB s ℚ X a ≃ₗ[ℂ] HB s ℂ X a :=
  (isBaseChange_HB s X a).equiv

theorem castB_natural (a : ℤ) (f : X ⟶ Y) (x : HB s ℚ Y a) :
    castB s X a (pullB s ℚ a f x) = pullB s ℂ a f (castB s Y a x) :=
  Cell.postS_pullS (SFT.anFunctor s) a (algebraMap ℚ ℂ).toAddMonoidHom
    (map (stableLevel 0 a) f) x

theorem compareB_castB (X : SimplicialObject (SFT S)) (ha : a < (n : ℤ))
    (x : (obj n X).HB s ℚ a) :
    castB s X a (compareB s ℚ X ha x) = compareB s ℂ X ha ((obj n X).castB s a ℚ ℂ x) :=
  Cell.postS_pullS (SFT.anFunctor s) a (algebraMap ℚ ℂ).toAddMonoidHom
    (incl X (show stableLevel 0 a ≤ n from stableLevel_le.mpr (by omega))) x

open scoped TensorProduct

@[simp] theorem complexification_tmul (X : SimplicialObject (SFT S)) (a : ℤ)
    (z : ℂ) (x : HB s ℚ X a) :
    complexification s X a (z ⊗ₜ[ℚ] x) = z • castB s X a x :=
  (isBaseChange_HB s X a).equiv_tmul z x

/-- Complexification of rational simplicial pullback is complex simplicial pullback. -/
theorem complexification_natural (a : ℤ) (f : X ⟶ Y) (x : ℂ ⊗[ℚ] HB s ℚ Y a) :
    complexification s X a ((pullB s ℚ a f).baseChange ℂ x) =
      pullB s ℂ a f (complexification s Y a x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, complexification_tmul, complexification_tmul,
      castB_natural, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Schemes

end StackMHS.Descent.SimplicialBetti
