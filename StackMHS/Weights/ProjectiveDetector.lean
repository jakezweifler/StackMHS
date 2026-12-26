module

public import StackMHS.Weights.ProjectiveExcision
public import StackMHS.Geometry.SmoothCoproduct
import StackMHS.Betti.Point.Residue

/-!
# Simultaneous detection of the highest weights

Assemble resolutions of the successive closed centers by a finite
disjoint union. One smooth projective surjection then detects the top
weight of every cohomology group. The construction is independent of
the embedding of the base field into ℂ.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence

namespace StackMHS

namespace MHS.Hom

variable {V T : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
    {M : MHS V} {N : MHS T}

/-- With weights ≤ i on the source and ≥ i on the target, an injection
on grᵂᵢ identifies the kernel exactly with Wᵢ₋₁. -/
theorem ker_eq_weight_of_top_injective (f : Hom M N) (i : ℤ)
    (hm : M.W i = ⊤) (hn : N.W (i - 1) = ⊥)
    (hi : Function.Injective (f.grWeightMap i)) :
    LinearMap.ker f.toLinearMap = M.W (i - 1) := by
  apply le_antisymm
  · intro x hx
    let y : M.W i := ⟨x,hm.symm ▸ Submodule.mem_top⟩
    have hy : (Filtered.previous M.W i).mkQ y = 0 := by
      apply hi
      rw [f.grWeightMap_mk, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change f.toLinearMap x ∈ N.W (i - 1)
      rw [hn]
      exact hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact hy
  · rw [← Submodule.comap_bot, ← hn, ← Submodule.map_le_iff_le_comap]
    exact f.mapW _

end MHS.Hom

namespace Betti

open MHSCat

variable {K : Type} [Field K] {X Y Z : SchFT K}

/-- One smooth projective cover detects the highest grades, simultaneously
for every embedding of K and every cohomological degree. -/
def HasProjectiveDetector (X : SchFT K) : Prop :=
  ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
    IsProper p.hom ∧ Surjective p.hom ∧
      ∀ (s : K →+* ℂ) (i : ℤ), Mono (schemeTopPull s i p)

theorem HasProjectiveDetector.smooth (X : SchFT K) [IsProjective X.π] [Smooth X.π] :
    HasProjectiveDetector X := by
  refine ⟨X,𝟙 X,inferInstance,inferInstance,?_,?_,?_⟩
  · rw [SFT.id_hom]; infer_instance
  · rw [SFT.id_hom]; infer_instance
  · intro s i
    rw [schemeTopPull_id]
    infer_instance

/-- The abstract blowup and its center cover the base. -/
theorem properExcision_cover (p : Y ⟶ X) (z : Z ⟶ X)
    (he : IsProperExcision z.hom p.hom) (x : X.X) :
    x ∈ Set.range p.hom ∨ x ∈ Set.range z.hom := by
  by_cases h : X.X.ptRes x ∈ Set.range z.hom.pt
  · obtain ⟨v,hv⟩ := h
    exact .inr ⟨v.support, by rw [← Scheme.pt.support_pt, hv, Scheme.pt.support_ptRes]⟩
  · obtain ⟨v,hv,_⟩ := he.lifts (X.X.ptRes x) h
    exact .inl ⟨v.support, by rw [← Scheme.pt.support_pt, hv, Scheme.pt.support_ptRes]⟩

/-- Join the covering schemes of the center and the modification. -/
theorem HasProjectiveDetector.excision [IsProper X.π] (p : Y ⟶ X) (z : Z ⟶ X)
    (he : IsProperExcision z.hom p.hom) (hY : HasProjectiveDetector Y)
    (hZ : HasProjectiveDetector Z) : HasProjectiveDetector X := by
  obtain ⟨Y',u,smY,prY,_,su,mu⟩ := hY
  obtain ⟨Z',v,smZ,prZ,_,sv,mv⟩ := hZ
  let D : Bool → SchFT K := Bool.rec (motive := fun _ => SchFT K) Y' Z'
  let a : ∀ b, D b ⟶ X := Bool.rec (motive := fun b => D b ⟶ X) (u ≫ p) (v ≫ z)
  let f : (∐ D) ⟶ X := Sigma.desc a
  have hf (b : Bool) : Sigma.ι D b ≫ f = a b := Sigma.ι_comp_desc a b
  have : ∀ b, Smooth (D b).π := by intro b; cases b; exact smY; exact smZ
  have : ∀ b, IsProjective (D b).π := by intro b; cases b; exact prY; exact prZ
  have hD := SFTSum.projective D
  refine ⟨∐ D,f,SFTSum.smooth D,hD,?_,?_,?_⟩
  · have := IsProjective.isProper (∐ D).π
    have : IsProper (f.hom ≫ X.π) := by rw [f.over]; infer_instance
    exact IsProper.of_comp _ X.π
  · constructor
    intro x
    rcases properExcision_cover p z he x with ⟨y,rfl⟩|⟨w,rfl⟩
    · obtain ⟨b,rfl⟩ := su.1 y
      refine ⟨(Sigma.ι D false).hom b, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, hf]
      rfl
    · obtain ⟨b,rfl⟩ := sv.1 w
      refine ⟨(Sigma.ι D true).hom b, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, hf]
      rfl
  · intro s i
    constructor
    intro T g k e
    have h (b : Bool) : g ≫ schemeTopPull s i (a b) = k ≫ schemeTopPull s i (a b) := by
      rw [← hf, schemeTopPull_comp, ← Category.assoc, e, Category.assoc]
    apply (properExcision_top_isPullback s i p z he).hom_ext
    · have := mu s i
      apply (cancel_mono (schemeTopPull s i u)).mp
      rw [Category.assoc, Category.assoc, ← schemeTopPull_comp]
      exact h false
    · have := mv s i
      apply (cancel_mono (schemeTopPull s i v)).mp
      rw [Category.assoc, Category.assoc, ← schemeTopPull_comp]
      exact h true

/-- Construction by proper excision, using only projective resolution. -/
theorem hasProjectiveDetector_of_projective [CharZero K] (X : SchFT K) [IsProjective X.π] :
    HasProjectiveDetector X := by
  apply Geometry.induction_projective HasProjectiveDetector HasProjectiveDetector.smooth
  intro T Y Z hT hY hsm hZ p z he hz
  have := IsProjective.isProper T.π
  exact HasProjectiveDetector.excision p z he (.smooth Y) hz

/-- The same proper surjection computes all the kernels before taking
the grade. In particular it does not depend on the degree. -/
theorem HasProjectiveDetector.exists_pullback_kernel [IsProper X.π]
    (h : HasProjectiveDetector X) :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧
        ∀ (s : K →+* ℂ) (i : ℤ), LinearMap.ker (schemePull s i p).toLinearMap =
          (schemeMHS s i X).W (i - 1) := by
  obtain ⟨Y,p,smY,prY,hp,hs,hi⟩ := h
  exact ⟨Y,p,smY,prY,hp,hs,fun s i => MHS.Hom.ker_eq_weight_of_top_injective _ _
    (scheme_proper_upper s i X) ((scheme_pure s i Y).below _ (by omega))
    ((MHSCat.mono_iff_injective _).mp (hi s i))⟩

end Betti
end StackMHS
