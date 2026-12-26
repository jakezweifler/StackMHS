module

public import StackMHS.Weights.ConvergenceCell
public import StackMHS.Weights.ConvergenceWeight

/-!
# The weight filtration as kernels of restriction to earlier cells

In a finite tower T₀ ⟶ ⋯ ⟶ Tₗ with the hypotheses of `CellTower.abutment`
and pure E₁ rows, W_q Hⁿ(Tₗ) is the kernel of restriction to T_{n−q}.
This is an equality of rational subspaces of the geometric Betti cohomology
in the original `Cell` interface, valid for every integer q.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CellTower

open FiniteTower

variable {K : Type} [Field K] {l : ℕ}
  (s : K →+* ℂ) (T : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ)

/-- Restriction from the final cell to an earlier stage. -/
abbrev restrict (n : ℕ) (p : ℤ) :
    (last T).HB (Sp.pt s) ℚ n →ₗ[ℚ] (stage T p).HB (Sp.pt s) ℚ n :=
  Cell.pullB (Sp.pt s) ℚ n (transition T (lower (cut l p)))

/-- The subspace killed by restriction is the image of the cone cohomology. -/
theorem ker_restrict (n : ℕ) (p : ℤ) :
    LinearMap.ker (restrict s T n p) =
      LinearMap.range (Cell.pullB (Sp.pt s) ℚ n
        (Cell.inCone (transition T (lower (cut l p))))) :=
  (Cell.exact_pullS_pullS (SFT.anFunctor (Sp.pt s)) ℚ
    (transition T (lower (cut l p))) n).linearMap_ker_eq

theorem lower_upper (i : Fin (l + 1)) :
    transition T (upper i) ≫ transition T (lower i) = transition T (lower ⊤) := by
  rw [← transition_comp]
  rfl

theorem interval_upper (i : Fin (l + 1)) :
    ((interval T).map (twoδ₂Toδ₁ (lower i) (upper i) (lower ⊤) rfl)).unop =
      leftArrow _ _ _ (lower_upper T i) := by
  change Cell.coneMap _ _ (transition T (upper i)) (transition T (𝟙 ⊥))
    (transition_square T (twoδ₂Toδ₁ (lower i) (upper i) (lower ⊤) rfl)) = _
  simp only [transition_id, leftArrow]
  rfl

variable [Geo.Mixed]

/-- The map from the cohomology of an interval ending at the final stage
to the cohomology of that stage. -/
abbrev toLast (n : ℕ) (i : Fin (l + 1)) :
    ((spectralObject s T).H n).obj (mk₁ (lower i)) ⟶ MHSCat.of (cellMHS (last T) s n) :=
  MHSCat.ofHom (cellPull s n (Cell.inCone (transition T (lower i))))

theorem interval_totalMap (n : ℕ) (i : Fin (l + 1)) :
    ((spectralObject s T).H n).map (twoδ₂Toδ₁ (lower i) (upper i) (lower ⊤) rfl) ≫
      totalMap s T n = toLast s T n i := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Cell.pull (cochains s) (Cell.inCone (transition T (lower ⊤)))).H n
      ((Cell.pull (cochains s)
        ((interval T).map (twoδ₂Toδ₁ (lower i) (upper i) (lower ⊤) rfl)).unop).H n x) = _
  rw [interval_upper]
  exact restrict_left _ _ _ (lower_upper T i) (cochains s) x

variable (hs : Supported s T) (ha : StartsAcyclic s T)

/-- The image of the cone restriction is the actual subobject used by convergence. -/
theorem toStep_ι (n q : ℕ) :
    (spectralObject s T).pOpcycles (lower (rowCut l n q)) (upper (rowCut l n q)) n ≫
      (abutment s T hs ha n).filtration.ι.app q = toLast s T n (rowCut l n q) := by
  let i := rowCut l n q
  change (spectralObject s T).pOpcycles (lower i) (upper i) n ≫
    (spectralObject s T).fromOpcycles (lower i) (upper i) (lower ⊤) rfl n ≫ totalMap s T n = _
  rw [(spectralObject s T).p_fromOpcycles_assoc, interval_totalMap]

/-- Each abutment step is the rational image of an interval cohomology group. -/
theorem step_range (n q : ℕ) :
    LinearMap.range (MHSCat.hom ((abutment s T hs ha n).filtration.ι.app q)).toLinearMap =
      LinearMap.range (MHSCat.hom (toLast s T n (rowCut l n q))).toLinearMap := by
  have he {A B D : MHSCat.{0}} (f : A ⟶ B) [Epi f] (g : B ⟶ D) :
      LinearMap.range (MHSCat.hom g).toLinearMap =
        LinearMap.range (MHSCat.hom (f ≫ g)).toLinearMap := by
    rw [MHSCat.hom_comp, MHS.Hom.comp_toLinearMap, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr ((MHSCat.epi_iff_surjective f).mp inferInstance), Submodule.map_top]
  rw [← toStep_ι s T hs ha n q]
  exact he ((spectralObject s T).pOpcycles (lower (rowCut l n q)) (upper (rowCut l n q)) n)
    ((abutment s T hs ha n).filtration.ι.app q)

include hs in
theorem isZero_tail_cell (n : ℕ) (p : ℤ) (hn : (n : ℤ) < p) :
    IsZero (((spectralObject s T).H n).obj (mk₁ (lower (cut l p)))) := by
  let := nonnegativeRows s T hs
  rw [← Int.toNat_of_nonneg (show 0 ≤ p by omega)]
  exact FiniteTower.isZero_tail _ _ _ (by omega)

variable (hp : ∀ p q : ℕ, p < l → (cellMHS (graded T p) s ((p : ℤ) + q)).IsPure q)

include hs ha hp in
/-- The geometric weight filtration on the final cell is given by kernels
of restriction to the increasing stages, shifted by cohomological degree. -/
theorem weight_eq_ker (n : ℕ) (q : ℤ) :
    (last T).W s ℚ n q = LinearMap.ker (restrict s T n (n - q)) := by
  have h := pureRows s T hs hp
  change (MHSCat.of (cellMHS (last T) s n)).str.W q = _
  by_cases hq : q < 0
  · have hz := isZero_tail_cell s T hs n (n - q) (by omega)
    rw [(abutment s T hs ha n).weight_zero_below h q hq, ker_restrict]
    change ⊥ = LinearMap.range (MHSCat.hom (toLast s T n (cut l (n - q)))).toLinearMap
    rw [hz.eq_of_src (toLast s T n (cut l (n - q))) 0, MHSCat.hom_zero,
      MHS.Hom.zero_toLinearMap, LinearMap.range_zero]
  by_cases hn : (n : ℤ) ≤ q
  · rw [(abutment s T hs ha n).weight_top_above h q hn]
    have : Subsingleton ((stage T (n - q)).HB (Sp.pt s) ℚ n) := by
      unfold stage
      rw [cut_top l (by omega)]
      exact ha n
    exact (LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ => Subsingleton.elim _ _)).symm
  lift q to ℕ using (show 0 ≤ q by omega)
  rw [ker_restrict]
  have hc : cut l (n - (q : ℤ)) = rowCut l n (q + 1) := congrArg (cut l) (by omega)
  rw [hc]
  exact ((abutment s T hs ha n).weight_eq_range_ι h (q := q) (by omega)).trans
    (step_range s T hs ha n (q + 1))

end StackMHS.Weights.CellTower
