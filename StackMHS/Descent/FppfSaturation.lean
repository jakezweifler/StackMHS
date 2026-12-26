module

public import StacksFrontier.AlgebraicGeometry.Descent.SmoothFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.QuasiCompactLocal
public import StacksFrontier.AlgebraicGeometry.Spaces.Presentation.BigFppfSite

/-!
# Smoothness from local lifts and the self-product

A morphism admitting lifts locally on the big fppf site is surjective.
If its self-base-change is smooth, then it is smooth over any scheme
on which a lift is given. Smoothness descends along the fppf covering
family by Stacks 02WH.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace StackMHS.Descent.StackEquivalence

theorem smooth_of_factor {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hs : Smooth (pullback.snd f f)) (k : Z ⟶ X) :
    Smooth (pullback.snd f (k ≫ f)) := by
  let a := pullback.fst f (k ≫ f)
  let b := pullback.snd f (k ≫ f)
  let d : pullback f (k ≫ f) ⟶ pullback f f :=
    pullback.lift a (b ≫ k) (by rw [Category.assoc]; exact pullback.condition)
  have h : IsPullback (d ≫ pullback.fst f f) b f (k ≫ f) := by
    rw [show d ≫ pullback.fst f f = a from pullback.lift_fst _ _ _]
    exact .of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := @Smooth)
    (h.of_right (pullback.lift_snd _ _ _) (.of_hasPullback f f)) hs

variable (B : BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {V : BigFppfOver B S hS} {X : Scheme.{u}} (f : X ⟶ B.inclusion.obj V.left)

/-- Local lifts along a covering sieve suffice. Neither the domain nor
the self-product of the morphism needs to lie in the big site. -/
theorem smooth_surjective_of_sieve (hs : Smooth (pullback.snd f f))
    {R : Sieve V} (hR : R ∈ BigFppfOver.topology B S hS V)
    (hl : ∀ ⦃T : BigFppfOver B S hS⦄ (g : T ⟶ V), R g →
      ∃ k : B.inclusion.obj T.left ⟶ X, k ≫ f = B.inclusion.map g.left) :
    Smooth f ∧ Surjective f := by
  have hr : Sieve.overEquiv V R ∈ B.topology V.left :=
    (B.topology.mem_over_iff R).mp hR
  obtain ⟨E, hE, hle⟩ := Space.exists_covering_refining_sieve B hr
  have hF : (E.map B.inclusion).presieve₀ ∈ Scheme.fppfPrecoverage (B.inclusion.obj V.left) := by
    rw [PreZeroHypercover.presieve₀_map]
    exact (Precoverage.mem_comap_iff).mp (B.isFppfCovering_of_isCovering hE)
  let F : Precoverage.ZeroHypercover Scheme.fppfPrecoverage (B.inclusion.obj V.left) :=
    ⟨E.map B.inclusion, hF⟩
  have hL (i : F.I₀) : ∃ k : F.X i ⟶ X, k ≫ f = F.f i :=
    hl _ ((Sieve.overEquiv_iff R (E.f i)).mp (hle _ _ ⟨i⟩))
  constructor
  · let inst := Stacks.Descent.isLocalAtTarget_fppfPrecoverage
      (@Smooth : MorphismProperty Scheme.{u})
    apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := @Smooth) F
    intro i
    obtain ⟨k, hk⟩ := hL i
    have hg := smooth_of_factor f hs k
    rw [hk] at hg
    exact hg
  · refine ⟨fun y => ?_⟩
    obtain ⟨i, z, hz⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp F.mem₀).1 y
    obtain ⟨k, hk⟩ := hL i
    exact ⟨k z, by rw [← hk] at hz; exact hz⟩

end StackMHS.Descent.StackEquivalence
