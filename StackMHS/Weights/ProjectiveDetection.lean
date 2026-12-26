module

public import StackMHS.Weights.ProjectiveDetector
public import StackMHS.Weights.ProjectiveChow

/-!
# Detection on arbitrary proper schemes

The highest possible weight of Hⁱ(X) for proper X, or H_cⁱ for a
compactifiable scheme, embeds into Hⁱ of one smooth projective scheme.
The same map works for every embedding and degree. Equivalently, Wᵢ₋₁
is the kernel before passing to the grade.

This does not give injectivity on ungraded cohomology. It isolates that
additional geometric requirement for purity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

open MHSCat

variable {K : Type} [Field K]

/-- Resolve both the modification and its center in Chow's lemma. -/
theorem hasProjectiveDetector_of_proper [CharZero K] (X : SchFT K) [IsProper X.π] :
    HasProjectiveDetector X := by
  apply Geometry.induction_proper HasProjectiveDetector HasProjectiveDetector.smooth
  intro T Y Z _ _ _ p z he
  exact HasProjectiveDetector.excision p z he

/-- A single cover detects the highest weights on all rational cohomology
groups, even for singular proper X. -/
theorem exists_smooth_projective_kernel [CharZero K] (X : SchFT K) [IsProper X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧
        ∀ (s : K →+* ℂ) (i : ℤ), LinearMap.ker (schemePull s i p).toLinearMap =
          (schemeMHS s i X).W (i - 1) :=
  (hasProjectiveDetector_of_proper X).exists_pullback_kernel

section Ordinary

variable (s : K →+* ℂ) (i : ℤ) (X : SchFT K) [IsProper X.π]

/-- The lower weights consist exactly of classes annihilated by all
pullbacks to smooth projective schemes. -/
theorem proper_mem_weight_iff_projective
    (x : Betti.cohom ℚ (X.pt (Sp.pt s)) i) :
    x ∈ (schemeMHS s i X).W (i - 1) ↔
      ∀ (Y : SchFT K) [Smooth Y.π] [IsProjective Y.π] (p : Y ⟶ X),
        (schemePull s i p).toLinearMap x = 0 := by
  constructor
  · intro hx Y _ _ p
    have h := (schemePull s i p).mapW (i - 1) ⟨x,hx,rfl⟩
    rwa [(scheme_pure s i Y).below _ (by omega), Submodule.mem_bot] at h
  · intro h
    let : CharZero K := s.charZero
    obtain ⟨Y,p,_,_,_,_,hk⟩ := exists_smooth_projective_kernel X
    rw [← hk s i]
    exact h Y p

/-- The same intersection of kernels results if every smooth
quasi-projective source is used. -/
theorem proper_mem_weight_iff_quasiProjective
    (x : Betti.cohom ℚ (X.pt (Sp.pt s)) i) :
    x ∈ (schemeMHS s i X).W (i - 1) ↔
      ∀ (Y : SchFT K) [Smooth Y.π] [IsQuasiProjective Y.π] (p : Y ⟶ X),
        (schemePull s i p).toLinearMap x = 0 := by
  constructor
  · intro hx Y _ _ p
    have h := (schemePull s i p).mapW (i - 1) ⟨x,hx,rfl⟩
    rwa [scheme_smooth_lower s i Y _ (by omega), Submodule.mem_bot] at h
  · intro h
    apply (proper_mem_weight_iff_projective s i X x).mpr
    intro Y _ _ p
    have := IsProjective.isQuasiProjective Y.π
    exact h Y p

/-- A geometric criterion for purity in degree i. Injectivity here
means injectivity on the full rational vector space. -/
theorem proper_pure_iff_projective_injective :
    (schemeMHS s i X).IsPure i ↔
      ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
        IsProper p.hom ∧ Surjective p.hom ∧ Function.Injective (schemePull s i p).toLinearMap := by
  constructor
  · intro hp
    let : CharZero K := s.charZero
    obtain ⟨Y,p,hY,prY,pp,sp,hk⟩ := exists_smooth_projective_kernel X
    exact ⟨Y,p,hY,prY,pp,sp,LinearMap.ker_eq_bot.mp ((hk s i).trans (hp.below _ (by omega)))⟩
  · rintro ⟨Y,p,_,_,_,_,hi⟩
    exact (scheme_pure s i Y).of_injective _ hi

end Ordinary

section Supports

variable (s : K →+* ℂ) (i : ℤ) {U Y : SchFT K}
    [Nonempty (Compactification U)] (A : ProperPair U) (p : Y ⟶ A.ambient)

/-- Map compactly supported classes to cohomology of a scheme over
a proper ambient, by projection of the relative classes and pullback. -/
abbrev compactSupportAmbientPull : compactSupport s i U ⟶ of (schemeMHS s i Y) :=
  (A.supportIso s i).hom ≫ ofHom (relativeProjection s i A.inclusion) ≫
    ofHom (schemePull s i p)

/-- An injection on the highest grade of the ambient detects the
highest grade with supports. -/
theorem compactSupportAmbientPull_mono (h : Mono (schemeTopPull s i p)) :
    Mono ((grWeight i).map (compactSupportAmbientPull s i A p)) := by
  have : IsProper A.boundary.π := by rw [← A.inclusion.over]; infer_instance
  have comp {R S T : MHSCat.{0}} (u : R ⟶ S) (v : S ⟶ T)
      (hu : Mono ((grWeight i).map u)) (hv : Mono ((grWeight i).map v)) :
      Mono ((grWeight i).map (u ≫ v)) := by rw [Functor.map_comp]; infer_instance
  exact comp (A.supportIso s i).hom _ inferInstance
    (comp (ofHom (relativeProjection s i A.inclusion)) (ofHom (schemePull s i p))
      ((MHSCat.mono_iff_injective _).mpr (relativeProjection_grWeight_injective s i A.inclusion)) h)

/-- The same smooth projective proper surjection over the ambient works
for all compactly supported groups of its open part. -/
theorem compactSupport_exists_smooth_projective_kernel [CharZero K] :
    ∃ (Y : SchFT K) (p : Y ⟶ A.ambient), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧
        ∀ (s : K →+* ℂ) (i : ℤ),
          LinearMap.ker (hom (compactSupportAmbientPull s i A p)).toLinearMap =
            (compactSupport s i U).str.W (i - 1) := by
  obtain ⟨Y,p,hY,prY,pp,sp,h⟩ := hasProjectiveDetector_of_proper A.ambient
  refine ⟨Y,p,hY,prY,pp,sp,fun s i => MHS.Hom.ker_eq_weight_of_top_injective _ _
    (compactSupport_weights s i U).2 ((scheme_pure s i Y).below _ (by omega)) ?_⟩
  exact (MHSCat.mono_iff_injective _).mp (compactSupportAmbientPull_mono s i A p (h s i))

end Supports
end StackMHS.Betti
