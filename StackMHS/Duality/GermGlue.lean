module

public import StackMHS.Duality.GermTrace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Gluing the top trace and proving duality from local cup products
-/

@[expose] public noncomputable section

open Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cx
open StackMHS.Betti.OpenPD.Gluing

namespace StackMHS.Betti.GermSum.Sections

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {s t : C(R,X)}
    {V W U : Set X} {i j n : ℤ}

abbrev form (τ : Module.Dual ℚ (top s t V n)) (e : i+j=n) :=
  ((cup s t V).HLinear (cup_bilinear _ _ _) e).compr₂ τ

theorem tracePair_refl (τ : Module.Dual ℚ (top s t V n)) (e : i+j=n) :
    tracePair τ Subset.rfl e = form τ e := by
  ext x y
  exact congrArg τ (send_refl Subset.rfl ((cup s t V).H e x y))

theorem ordinary_neg (s t : C(R,X)) (V : Set X) (hi : i < 0) :
    Subsingleton ((ordinary s t V).H i) := by
  have hz (x : (ordinary s t V).H i) : x = 0 := by
    obtain ⟨x,hx,rfl⟩ := cl_surj x
    have h : x = 0 := by
      obtain ⟨x,rfl⟩ := read_surjective _ _ _ _ x
      have e : x = 0 := val_injective s t i
        ((OAI.NumberTheory.Transcendence.Betti.Zone.isGE i hi).elim _ _)
      rw [e,map_zero]
    subst x
    exact cl_zero
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem top_high (τ : Module.Dual ℚ (top s t V n))
    (h : ∀ (i j : ℤ) (e : i+j=n), Bijective (form τ e)) :
    Subsingleton (top s t V (n+1)) := by
  have := ordinary_neg s t V (show (-1 : ℤ) < 0 by decide)
  exact (Module.subsingleton_dual_iff ℚ).mp (h (-1) (n+1) (by omega)).2.subsingleton

/-- Local input is restricted to single-chart opens. No local choices occur
in the global comparison beyond evaluation against the glued trace. -/
theorem exists_trace_of_local {B : Set X → Prop}
    (spl : ∀ {V W : Set X}, IsOpen V → IsOpen W → Saturated s t V → Saturated s t W →
      Splits s t V W ∧ Splits s t Vᶜ Wᶜ)
    (op : ∀ V, B V → IsOpen V) (sat : ∀ V, B V → Saturated s t V)
    (down : ∀ {V W : Set X}, B V → W ⊆ V → IsOpen W → Saturated s t W → B W)
    (tr : ∀ V, B V → Module.Dual ℚ (top s t V n))
    (compat : ∀ V W hv hw (u : V ⊆ W) x, tr W hw (send s t n u x) = tr V hv x)
    (localPD : ∀ V hv (i j : ℤ) (e : i+j=n), Bijective (form (tr V hv) e))
    (g : Generated B U) :
    ∃ τ : Module.Dual ℚ (top s t U n),
      (∀ V, ∀ hv : B V, ∀ v : V ⊆ U, ∀ x, τ (send s t n v x) = tr V hv x) ∧
      ∀ (i j : ℤ) (e : i+j=n), Bijective (form τ e) := by
  obtain ⟨τ,extn,_⟩ := trace_finite
    (fun o p a d => (spl o p a d).1) op sat down
    (fun V hv => top_high _ (localPD V hv)) tr compat g
  have h : (adjoint τ (Subset.rfl (s := U))).Qiso := by
    refine adjoint_finite τ spl op sat ?_ g _
    intro V hv W hWV o a u i j e
    have hw := down hv hWV o a
    have eq : tracePair τ u e = form (tr W hw) e := by
      ext x y
      exact extn W hw u ((cup s t W).H e x y)
    rw [eq]
    exact localPD _ hw i j e
  refine ⟨τ,extn,fun i j e => ?_⟩
  rw [← tracePair_refl, bijective_tracePair_iff]
  exact h i

end StackMHS.Betti.GermSum.Sections
