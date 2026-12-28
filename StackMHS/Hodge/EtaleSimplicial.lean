module

public import StackMHS.Hodge.EtaleSimplicialRestrict
public import StackMHS.Hodge.EtaleGroupoid
public import StackMHS.Weights.FiniteTransferMHS

/-!
# Vanishing of positive-degree weight zero from cartesian face squares

The first face has finite étale restriction over an invariant dense open.
Restriction preserves analytic path components of the smooth levels and
therefore preserves weight zero of stable simplicial cohomology. The
restricted cohomology embeds by transfer in the ordinary cohomology of
its smooth vertex scheme. Only the first two levels need separate geometric
hypotheses, so the result applies also to simplicial schemes cartesian
over an étale groupoid nerve.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS.Betti.EtaleSimplicial

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    (sm : ∀ p : ℕ, Smooth (Y _⦋p⦌).π)
    (qp : ∀ p : ℕ, IsQuasiProjective (Y _⦋p⦌).π)
    (et : ∀ p : ℕ, Etale (Y.δ (0 : Fin (p + 2))).hom)
    (et1 : Etale (target Y))
    (pb : ∀ {p : ℕ} (i : Fin (p + 2)),
      IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i))

section Propagation

include pb in
/-- The cartesian face squares propagate first-face properties upwards. -/
theorem first_face_property (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] (h : P (source Y)) (p : ℕ) :
    P (Y.δ (0 : Fin (p + 2))).hom := by
  induction p with
  | zero => exact h
  | succ p ih => exact P.of_isPullback (SFT.isPullback_hom (pb (0 : Fin (p + 2)))) ih

include pb in
theorem level_smooth [Smooth (Y _⦋0⦌).π] [Etale (source Y)] (p : ℕ) :
    Smooth (Y _⦋p⦌).π := by
  induction p with
  | zero => infer_instance
  | succ p ih =>
    have := first_face_property Y pb (@Etale) inferInstance p
    rw [← (Y.δ (0 : Fin (p + 2))).over]
    infer_instance

include pb in
theorem level_quasiProjective [IsQuasiProjective (Y _⦋0⦌).π]
    [IsQuasiProjective (Y _⦋1⦌).π] (p : ℕ) : IsQuasiProjective (Y _⦋p⦌).π := by
  induction p with
  | zero => infer_instance
  | succ p ih =>
    have : IsQuasiProjective (source Y ≫ (Y _⦋0⦌).π) := by
      rw [source, (Y.δ (0 : Fin 2)).over]
      infer_instance
    have := first_face_property Y pb (@IsQuasiProjective)
      (IsQuasiProjective.of_comp _ (Y _⦋0⦌).π) p
    rw [← (Y.δ (0 : Fin (p + 2))).over]
    exact IsQuasiProjective.comp _ _

end Propagation

section Restriction

variable (V : (Y _⦋0⦌).X.Opens) (hv : source Y ⁻¹ᵁ V = target Y ⁻¹ᵁ V)

include sm in
theorem restrict_smooth (p : ℕ) : Smooth ((restrict Y V hv) _⦋p⦌).π := by
  have := sm p
  change Smooth ((levelOpen Y V p).ι ≫ (Y _⦋p⦌).π)
  infer_instance

include qp in
theorem restrict_qp (p : ℕ) : IsQuasiProjective ((restrict Y V hv) _⦋p⦌).π := by
  have := qp p
  have : IsQuasiProjective (levelOpen Y V p).ι := IsQuasiProjective.of_isImmersion _
  exact IsQuasiProjective.comp (levelOpen Y V p).ι (Y _⦋p⦌).π

include et pb in
/-- All hypotheses of the transfer contraction hold after shrinking. -/
theorem restrict_transfer (hf : IsFinite (source Y ∣_ V)) :
    FiniteTransfer.Cartesian (restrict Y V hv) where
  proper := by
    have := restrict_finite Y V hv hf
    exact first_face_property _ (fun i => restrict_cartesian Y V hv i (pb i))
      (@IsProper) inferInstance
  etale p := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (inclusion_face Y V hv (0 : Fin (p + 2)))).flip (et p)
  cartesian i := restrict_cartesian Y V hv i (pb i)

include et sm in
theorem inclusion_components (hd : Dense (V : Set (Y _⦋0⦌).X)) (p : ℕ) :
    Function.Bijective (componentMap (Sp.pt s) ((inclusion Y V hv).app (op ⦋p⦌))) := by
  have := sm p
  apply componentMap_bijective_of_dense s ((Y _⦋p⦌).openImm (levelOpen Y V p))
  change Dense (Set.range (levelOpen Y V p).ι)
  rw [Scheme.Opens.range_ι]
  exact levelOpen_dense Y V hv hd et p

include et sm qp in
/-- Restricting to the invariant dense open does not change W₀. -/
theorem weightZeroIso_of_dense (hd : Dense (V : Set (Y _⦋0⦌).X)) (n : ℕ) :
    IsIso ((MHSCat.weight 0).map ((simplicialFunctor s n).map (inclusion Y V hv).op)) := by
  apply (isIso_weightZero_iff_components s (inclusion Y V hv)
    (fun p _ => sm p) (fun p _ => restrict_smooth Y sm V hv p)
    (fun p _ => qp p) (fun p _ => restrict_qp Y qp V hv p)
    (Nat.lt_succ_self n)).mpr
  have := isIso_componentPull_of_bijective_components _ _
    (inclusion_components s Y sm et V hv hd)
  infer_instance

end Restriction

/-- The finite case follows by restriction to the vertex scheme. -/
theorem weightZero_finite [Smooth (Y _⦋0⦌).π] [IsQuasiProjective (Y _⦋0⦌).π]
    (hY : FiniteTransfer.Cartesian Y) (n : ℕ) (hn : 0 < n) :
    (simplicialMHS s n Y).W 0 = ⊥ := by
  have := Weights.FiniteTransfer.vertex_mono s n hY
  exact MHSCat.weight_bot_of_weightMono (vertexRestriction s Y n)
    (scheme_smooth_lower s n (Y _⦋0⦌) 0 (by omega))

include sm qp et et1 pb in
/-- In positive degree, W₀ vanishes for smooth quasi-projective levels
with étale first faces, étale second endpoint and cartesian face squares. -/
theorem weightZero_vanishes (n : ℕ) (hn : 0 < n) :
    (simplicialMHS s n Y).W 0 = ⊥ := by
  have : Etale (source Y) := et 0
  obtain ⟨V, hd, hv, hf⟩ := exists_invariant_finite Y (pb (0 : Fin 2))
  have := weightZeroIso_of_dense s Y sm qp et V hv hd n
  have := restrict_smooth Y sm V hv 0
  have := restrict_qp Y qp V hv 0
  exact MHSCat.weight_bot_of_weightMono ((simplicialFunctor s n).map (inclusion Y V hv).op)
    (weightZero_finite s _ (restrict_transfer Y et pb V hv hf) n hn)

include pb in
/-- Only level zero must be smooth and only levels zero and one need
be checked for quasi-projectivity and étaleness of the two endpoint maps. -/
theorem weightZero_of_faces [Smooth (Y _⦋0⦌).π] [IsQuasiProjective (Y _⦋0⦌).π]
    [IsQuasiProjective (Y _⦋1⦌).π] [Etale (source Y)] [Etale (target Y)]
    (n : ℕ) (hn : 0 < n) : (simplicialMHS s n Y).W 0 = ⊥ :=
  weightZero_vanishes s Y (level_smooth Y pb) (level_quasiProjective Y pb)
    (first_face_property Y pb (@Etale) inferInstance) inferInstance pb n hn

end StackMHS.Betti.EtaleSimplicial
