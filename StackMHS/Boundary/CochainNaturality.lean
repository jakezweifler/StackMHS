module

public import StackMHS.Boundary.CochainQuotient

/-!
# Naturality tools for comparing cochain presentations

These lemmas keep track of representatives in degrees zero and one, and of
maps of the three-term presentations used to shift cohomology in higher
degrees.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

universe v

namespace StackMHS.Boundary.Cochain

section Initial

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
  (K : CochainComplex (ModuleCat.{v} ℚ) ℕ)

theorem initial_π (e : K.X 0 ≃ₗ[ℚ] V) (f : W →ₗ[ℚ] V) (hf : Function.Injective f)
    (hem : ∀ x : K.X 0, K.d 0 1 x = 0 ↔ e x ∈ LinearMap.range f)
    (z : K.cycles 0) :
    f (initial K e f hf hem (K.homologyπ 0 z)) = e (K.iCycles 0 z) := by
  have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i)
  have h := K.shape 0 0 (by intro h; exact Nat.succ_ne_zero 0 h)
  change f (cycles K 0 e f hf hem ((K.isoHomologyπ 0 0 hp h).inv (K.homologyπ 0 z))) = _
  rw [← ModuleCat.comp_apply, K.isoHomologyπ_hom_inv_id]
  exact cycles_apply K 0 e f hf hem z

variable (n : ℕ) (e : K.X (n + 1) ≃ₗ[ℚ] V) (f : W →ₗ[ℚ] V) (hf : Function.Injective f)
  (hem : ∀ x : K.X (n + 1), K.d (n + 1) (n + 2) x = 0 ↔ e x ∈ LinearMap.range f)

theorem classOf_π (x : W) (z : K.cycles (n + 1)) (h : e (K.iCycles (n + 1) z) = f x) :
    classOf K n e f hf hem x = K.homologyπ (n + 1) z := by
  change K.homologyπ (n + 1) ((cycles K (n + 1) e f hf hem).symm x) = _
  apply congrArg (K.homologyπ (n + 1))
  apply iCycles_injective
  apply e.injective
  rw [cycles_symm_apply, h]

/-- The classes specified by maps onto cocycles are natural in both presentations. -/
theorem classOf_natural {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W']
    [Module ℚ V'] [Module ℚ W']
    {K' : CochainComplex (ModuleCat.{v} ℚ) ℕ} (e' : K'.X (n + 1) ≃ₗ[ℚ] V')
    (f' : W' →ₗ[ℚ] V') (hf' : Function.Injective f')
    (hem' : ∀ x : K'.X (n + 1), K'.d (n + 1) (n + 2) x = 0 ↔ e' x ∈ LinearMap.range f')
    (a : K ⟶ K') (x : W) (x' : W')
    (h : e' (a.f (n + 1) (e.symm (f x))) = f' x') :
    homologyMap a (n + 1) (classOf K n e f hf hem x) = classOf K' n e' f' hf' hem' x' := by
  let z := (cycles K (n + 1) e f hf hem).symm x
  change homologyMap a (n + 1) (K.homologyπ (n + 1) z) = _
  rw [homologyMap_on_cycle]
  symm
  apply classOf_π
  have he : K.iCycles (n + 1) z = e.symm (f x) :=
    e.eq_symm_apply.mpr (cycles_symm_apply ..)
  rw [cyclesMap_apply, he]
  exact h

end Initial

section Shift

variable {C : Type*} [Category C] [Abelian C]
  {K L P Q : CochainComplex C ℕ} (a : K ⟶ L) (b : P ⟶ Q)

private theorem sc_natural (i j k : ℕ)
    (hi : (ComplexShape.up ℕ).prev j = i) (hk : (ComplexShape.up ℕ).next j = k) :
    homologyMap a j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C _ i j k).map a) := by
  subst i k
  rw [homologyIsoSc'_eq_refl, homologyIsoSc'_eq_refl, Iso.refl_hom, Iso.refl_hom,
    Category.comp_id, Category.id_comp]
  rfl

/-- The three terms starting in degree n compute the cohomology in degree n + 1. -/
abbrev window (K : CochainComplex C ℕ) (n : ℕ) :=
  K.homologyIsoSc' n (n + 1) (n + 2) ((ComplexShape.up ℕ).prev_eq' rfl)
    ((ComplexShape.up ℕ).next_eq' rfl)

/-- A natural comparison on three terms induces a natural comparison
on the middle cohomology, including shifts of the index. -/
theorem window_natural (i j : ℕ)
    (e : K.sc' i (i + 1) (i + 2) ≅ P.sc' j (j + 1) (j + 2))
    (e' : L.sc' i (i + 1) (i + 2) ≅ Q.sc' j (j + 1) (j + 2))
    (h : (shortComplexFunctor' C _ i (i + 1) (i + 2)).map a ≫ e'.hom =
      e.hom ≫ (shortComplexFunctor' C _ j (j + 1) (j + 2)).map b) :
    homologyMap a (i + 1) ≫ (window L i ≪≫ ShortComplex.homologyMapIso e' ≪≫
      (window Q j).symm).hom =
      (window K i ≪≫ ShortComplex.homologyMapIso e ≪≫ (window P j).symm).hom ≫
        homologyMap b (j + 1) := by
  rw [← cancel_mono (window Q j).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [window, window, sc_natural b]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, sc_natural a, Category.assoc]
  change _ ≫ ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap e'.hom =
    _ ≫ ShortComplex.homologyMap e.hom ≫ ShortComplex.homologyMap _
  rw [← ShortComplex.homologyMap_comp, h, ShortComplex.homologyMap_comp]

end Shift

end StackMHS.Boundary.Cochain
