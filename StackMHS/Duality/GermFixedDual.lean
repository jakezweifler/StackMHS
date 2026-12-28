module

public import StackMHS.Duality.GermSliceOrdinary
public import StackMHS.Duality.OpenPDCompactTrace

/-!
# Perfect duality on finite-action opens

The chart opens can have infinite-dimensional cohomology. Only the
map from ordinary cohomology to the full algebraic dual of compact
supports is inverted here. The two finite averages are adjoint.
-/

@[expose] public noncomputable section

open Function
open OAI.NumberTheory.Transcendence
open scoped Classical

namespace StackMHS.Betti.GermSum.Slice

variable {Γ : Type*} [Group Γ] [Finite Γ]
    {A B : Cx.{0}} [A.Scalar ℚ] [B.Scalar ℚ]
    (F : Γ → (A ⟶ₖ A)) (G : Γ → (B ⟶ₖ B))
    {i j : ℤ} (p : A.H i →ₗ[ℚ] B.H j →ₗ[ℚ] ℚ)

theorem restrict_reynolds (hmul : ∀ g h, (F g).comp (F h) = F (h*g)) (x : A.H i) :
    (reynolds F).H i x ∈ fixedH F i := by
  intro g
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, comp_reynolds _ hmul]

theorem adjoint_reynolds
    (inv : ∀ g x y, p ((F g).H i x) y = p x ((G g⁻¹).H j y)) (x : A.H i) (y : B.H j) :
    p ((reynolds F).H i x) y = p x ((reynolds G).H j y) := by
  let _ := Fintype.ofFinite Γ
  simp only [reynolds, Cx.Hom.smul_H, Cx.Hom.sum_H, AddMonoidHom.smul_apply,
    AddMonoidHom.finsetSum_apply, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, inv]
  exact congrArg ((Fintype.card Γ : ℚ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.inv Γ) (fun g => p x ((G g).H j y)))

/-- Restriction preserves perfectness in the direction of the compact dual. -/
theorem fixed_bijective
    (hmul : ∀ g h, (F g).comp (F h) = F (h*g))
    (gmul : ∀ g h, (G g).comp (G h) = G (h*g))
    (inv : ∀ g x y, p ((F g).H i x) y = p x ((G g⁻¹).H j y))
    (hp : Bijective p) :
    Bijective (p.compl₁₂ (fixedH F i).subtype (fixedH G j).subtype) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply hp.1
    ext z
    have h := DFunLike.congr_fun e (⟨_,restrict_reynolds G gmul z⟩ : fixedH G j)
    change p x.val ((reynolds G).H j z) = p y.val ((reynolds G).H j z) at h
    rwa [← adjoint_reynolds F G p inv, ← adjoint_reynolds F G p inv,
      reynolds_id_H F x.property, reynolds_id_H F y.property] at h
  · intro l
    obtain ⟨L,hL⟩ := l.exists_extend
    obtain ⟨x,hx⟩ := hp.2 L
    refine ⟨⟨_,restrict_reynolds F hmul x⟩, ?_⟩
    ext y
    change p ((reynolds F).H i x) y.val = l y
    rw [adjoint_reynolds F G p inv, reynolds_id_H G y.property, hx]
    exact DFunLike.congr_fun hL y

variable {Y : Type} [TopologicalSpace Y] (ρ : Γ →* (Y ≃ₜ Y)) {n : ℤ}

omit [Finite Γ] in
theorem adjoint_action (τ : Module.Dual ℚ ((compact Y).H n))
    (inv : ∀ g y, τ ((compactAction ρ g).H n y) = τ y)
    (e : i+j=n) (g : Γ) (x : (cochains Y).H i) (y : (compact Y).H j) :
    τ ((compactCup Y).H e ((ordinaryAction ρ g).H i x) y) =
      τ ((compactCup Y).H e x ((compactAction ρ g⁻¹).H j y)) := by
  have h : (compactCup Y).Maps (compactCup Y) (ordinaryAction ρ g)
      (compactAction ρ g) (compactAction ρ g) := fun _ _ _ a u v => compactPull_cup _ a u v
  have he : (compactAction ρ g).H j ((compactAction ρ g⁻¹).H j y) = y := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, compactAction_mul, inv_mul_cancel]
    have h1 : compactAction ρ 1 = Cx.Hom.id _ := by
      refine Cx.Hom.ext fun i z => (compactSupport Y).val_ext ?_
      rw [compactAction, map_one]
      change (pull (.id Y)).f i ((val Y).f i z) = _
      rw [pull_id]
      rfl
    rw [h1, Cx.Hom.id_H]
    rfl
  rw [← inv g ((compactCup Y).H e x _), h.H e, he]

/-- A change of variables and multiplication by a nonzero rational
number preserve bijectivity to the full algebraic dual. -/
theorem bijective_transport {M N P Q : Type}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
    (a : M ≃ₗ[ℚ] P) (b : N ≃ₗ[ℚ] Q) (f : P →ₗ[ℚ] Module.Dual ℚ Q)
    (g : M →ₗ[ℚ] Module.Dual ℚ N) (k : ℚ) (hk : k ≠ 0)
    (h : ∀ x y, g x y = k * f (a x) (b y)) (hf : Bijective f) : Bijective g := by
  have e : g = (b.toLinearMap.dualMap.comp (f.comp a.toLinearMap)).comp
      (k • LinearMap.id) := by
    ext x y
    change g x y = f (a (k • x)) (b y)
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, h]
  rw [e]
  refine ((LinearMap.dualMap_bijective_iff.mpr b.bijective).comp
    (hf.comp a.bijective)).comp ?_
  exact ⟨fun _ _ he => smul_right_injective M hk he,
    fun x => ⟨k⁻¹ • x, smul_inv_smul₀ hk x⟩⟩

theorem fixed_compact_bijective (τ : Module.Dual ℚ ((compact Y).H n))
    (inv : ∀ g y, τ ((compactAction ρ g).H n y) = τ y)
    (e : i+j=n)
    (hp : Bijective (((compactCup Y).HLinear (OpenPD.compactCup_bilinear Y) e).compr₂ τ)) :
    Bijective ((((compactCup Y).HLinear (OpenPD.compactCup_bilinear Y) e).compr₂ τ).compl₁₂
      (fixedOrdinary ρ i).subtype (fixedCompact ρ j).subtype) :=
  fixed_bijective _ _ _ (ordinaryAction_mul ρ) (compactAction_mul ρ) (adjoint_action ρ τ inv e) hp

end StackMHS.Betti.GermSum.Slice
