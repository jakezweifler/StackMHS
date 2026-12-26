module

public import StackMHS.Betti.SheafComparison
public import StackMHS.Hodge.BettiComparison
public import StackMHS.Hodge.Deligne.WeightOps
public import StackMHS.Hodge.FilteredExact
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Rational weight filtration on formal complexes of schemes

Take the absolute weights from the extended Leray filtration after décalage
over the complex embedding. The singular and sheaf cohomology comparison and
change of coefficients show that the complex weights are defined over ℚ.
The subspaces form a contravariant functor, and the cone boundary preserves
them. No assumption on the geometric Hodge filtration enters these results.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace StackMHS.Betti

variable {K : Type} [Field K] (X : Cell (SchFT K)) (s : K →+* ℂ) (i w : ℤ)

/-- The rational geometric weight step becomes exactly the complex weight step. -/
theorem complexifyHB_weight :
    ((X.W s ℚ i w).baseChange ℂ).map (complexifyHB X (Sp.pt s) i).toLinearMap =
      X.W s ℂ i w :=
  (complexifyHB_subspace X (Sp.pt s) i _).trans (X.span_castB_W s i w ℚ ℂ)

theorem mem_complexifyHB_weight (x : ℂ ⊗[ℚ] X.HB (Sp.pt s) ℚ i) :
    complexifyHB X (Sp.pt s) i x ∈ X.W s ℂ i w ↔ x ∈ (X.W s ℚ i w).baseChange ℂ := by
  rw [← complexifyHB_weight]
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem conjugate_mem_weight (x : X.HB (Sp.pt s) ℂ i) :
    X.coeffB (Sp.pt s) i (starRingEnd ℂ) x ∈ X.W s ℂ i w ↔ x ∈ X.W s ℂ i w := by
  obtain ⟨x, rfl⟩ := (complexifyHB X (Sp.pt s) i).surjective x
  rw [← complexifyHB_conj, mem_complexifyHB_weight, mem_complexifyHB_weight,
    ← mem_conjSub, conjSub_baseChange]

variable {X} {Y : Cell (SchFT K)}

theorem preserves_pullB (f : X ⟶ Y) :
    Filtered.Preserves (Y.W s ℚ i) (X.W s ℚ i) (Cell.pullB (Sp.pt s) ℚ i f) :=
  fun _ => Submodule.map_le_iff_le_comap.mpr fun _ => Cell.pullB_mem_W f

theorem preserves_δB (f : X ⟶ Y) {j : ℤ} (h : i + 1 = j) :
    Filtered.Preserves (X.W s ℚ i) ((Cell.cone f).W s ℚ j) (Cell.δB (Sp.pt s) ℚ f h) :=
  fun _ => Submodule.map_le_iff_le_comap.mpr fun _ => Cell.δB_mem_W f h

/-- A single rational weight step of Betti cohomology, functorially in the cell. -/
def weightFunctor : (Cell (SchFT K))ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj X := ModuleCat.of ℚ (X.unop.W s ℚ i w)
  map f := ModuleCat.ofHom (Filtered.levelMap (preserves_pullB s i f.unop) w)
  map_id X := by
    ext x
    exact DFunLike.congr_fun (Cell.pullS_id (SFT.anFunctor (Sp.pt s)) ℚ i) x.val
  map_comp f g := by
    ext x
    exact Cell.pullS_comp_apply (SFT.anFunctor (Sp.pt s)) ℚ i g.unop f.unop x.val

/-- The connecting homomorphism restricted to a single rational weight step. -/
def weightConnecting (f : X ⟶ Y) {j : ℤ} (h : i + 1 = j) :
    X.W s ℚ i w →ₗ[ℚ] (Cell.cone f).W s ℚ j w :=
  Filtered.levelMap (preserves_δB s i f h) w

@[simp] theorem weightConnecting_apply (f : X ⟶ Y) {j : ℤ} (h : i + 1 = j)
    (x : X.W s ℚ i w) :
    (weightConnecting s i w f h x : (Cell.cone f).HB (Sp.pt s) ℚ j) =
      Cell.δB (Sp.pt s) ℚ f h x := rfl

end StackMHS.Betti
