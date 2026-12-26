module

public import StackMHS.Hodge.Category
public import StackMHS.Hodge.Pure

/-!
# Transport of a mixed Hodge structure along a rational equivalence

This lets us put the geometric filtrations on a chosen cohomology group
even when the construction uses an isomorphic cochain model. Both comparison
maps are filtered. Uniqueness follows from strictness.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace StackMHS.MHS
universe u

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

omit [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] in
theorem conjSub_map_baseChange (S : Submodule ℂ (ℂ ⊗[ℚ] U)) (e : U ≃ₗ[ℚ] V) :
    conjSub (S.map (e.toLinearMap.baseChange ℂ)) =
      (conjSub S).map (e.toLinearMap.baseChange ℂ) := by
  ext y
  obtain ⟨x, rfl⟩ := (e.baseChange ℚ ℂ U V).surjective y
  have hm (v : ℂ ⊗[ℚ] U) (P : Submodule ℂ (ℂ ⊗[ℚ] U)) :
      e.toLinearMap.baseChange ℂ v ∈ P.map (e.toLinearMap.baseChange ℂ) ↔ v ∈ P := by
    constructor
    · rintro ⟨z,hz,he⟩
      exact (e.baseChange ℚ ℂ U V).injective he ▸ hz
    · exact fun h => ⟨v,h,rfl⟩
  change e.toLinearMap.baseChange ℂ x ∈ _ ↔ e.toLinearMap.baseChange ℂ x ∈ _
  rw [mem_conjSub, conjC_natural, hm, hm, mem_conjSub]

variable (M : MHS U) (e : U ≃ₗ[ℚ] V)

/-- Transport W over ℚ and F over ℂ. -/
def transport : MHS V where
  W n := (M.W n).map e.toLinearMap
  F p := (M.F p).map (e.toLinearMap.baseChange ℂ)
  opposed := by
    simp only [baseChange_map, conjSub_map_baseChange]
    exact M.opposed.orderIso (Submodule.orderIsoMapComap (e.baseChange ℚ ℂ U V))

@[simp] theorem transport_W (n : ℤ) :
    (M.transport e).W n = (M.W n).map e.toLinearMap := rfl

@[simp] theorem transport_F (p : ℤ) :
    (M.transport e).F p = (M.F p).map (e.toLinearMap.baseChange ℂ) := rfl

/-- A change of rational model, as a morphism of MHS. -/
def transportTo : Hom M (M.transport e) := ⟨e.toLinearMap, fun _ => le_rfl, fun _ => le_rfl⟩

/-- Inverse comparison with the original model. -/
def transportFrom : Hom (M.transport e) M := (M.transportTo e).inverse e.bijective

@[simp] theorem transportTo_apply (x : U) : M.transportTo e x = e x := rfl

@[simp] theorem transportFrom_apply (x : V) : M.transportFrom e x = e.symm x := by
  have h := congrArg (fun f : Hom (M.transport e) (M.transport e) => f x)
    ((M.transportTo e).comp_inverse e.bijective)
  exact e.injective (h.trans (e.apply_symm_apply x).symm)

@[simp] theorem transport_refl : M.transport (LinearEquiv.refl ℚ U) = M := by
  apply MHS.ext <;> funext n <;> simp [LinearMap.baseChange_id]

theorem transport_trans (f : V ≃ₗ[ℚ] W) :
    (M.transport e).transport f = M.transport (e.trans f) := by
  apply MHS.ext <;> funext n <;>
    simp only [transport_W, transport_F, LinearEquiv.coe_trans, LinearMap.baseChange_comp,
      Submodule.map_comp]

@[simp] theorem transport_symm : (M.transport e).transport e.symm = M := by
  rw [transport_trans, LinearEquiv.self_trans_symm, transport_refl]

/-- Any filtered comparison with underlying equivalence e determines both
target filtrations uniquely. -/
theorem transport_eq_of_hom {N : MHS V} (f : Hom M N) (h : f.toLinearMap = e.toLinearMap) :
    M.transport e = N := by
  have hf : Function.Surjective f.toLinearMap := h.symm ▸ e.surjective
  have hc : Function.Surjective (f.toLinearMap.baseChange ℂ) :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective ℚ ℂ f.toLinearMap).mpr hf
  apply MHS.ext
  · funext n
    rw [transport_W, ← h, f.strictW, LinearMap.range_eq_top.mpr hf, top_inf_eq]
  · funext n
    rw [transport_F, ← h, f.strictF, LinearMap.range_eq_top.mpr hc, top_inf_eq]

theorem IsPure.transport {M : MHS U} {i : ℤ} (h : M.IsPure i) :
    (M.transport e).IsPure i where
  below j hj := by rw [transport_W, h.below j hj, Submodule.map_bot]
  above j hj := by
    rw [transport_W, h.above j hj, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

/-- Lift a specified linear map by a commuting square with filtered models.
The underlying map is definitionally the supplied map. -/
def Hom.transport {U' V' : Type*} [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
    [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V'] {M : MHS U} {N : MHS V}
    (f : Hom M N) (a : U ≃ₗ[ℚ] U') (b : V ≃ₗ[ℚ] V') (g : U' →ₗ[ℚ] V')
    (comm : ∀ x, b (f x) = g (a x)) : Hom (M.transport a) (N.transport b) := by
  have e : b.toLinearMap.comp f.toLinearMap = g.comp a.toLinearMap := LinearMap.ext comm
  refine ⟨g, fun n => ?_, fun p => ?_⟩
  · rw [transport_W, transport_W, ← Submodule.map_comp, ← e, Submodule.map_comp]
    exact Submodule.map_mono (f.mapW n)
  · rw [transport_F, transport_F, ← Submodule.map_comp, ← LinearMap.baseChange_comp,
      ← e, LinearMap.baseChange_comp, Submodule.map_comp]
    exact Submodule.map_mono (f.mapF p)

/-- Identify two models when they live in the same universe. -/
def transportIso {A B : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (N : MHS A) (a : A ≃ₗ[ℚ] B) : MHSCat.of N ≅ MHSCat.of (N.transport a) where
  hom := MHSCat.ofHom (N.transportTo a)
  inv := MHSCat.ofHom (N.transportFrom a)
  hom_inv_id := (N.transportTo a).inverse_comp a.bijective
  inv_hom_id := (N.transportTo a).comp_inverse a.bijective

end StackMHS.MHS
