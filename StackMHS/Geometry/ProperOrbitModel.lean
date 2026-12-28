module

public import StackMHS.Geometry.ProperOrbitCompact
public import StackMHS.Geometry.ProperOrbitChange

/-!
# Properness and compactness for every presentation

Apply smooth descent to the two legs of a common refinement.
Even if the chosen presentation has no quasi-projective chart,
one can use a different affine chart to prove compactness.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.SchemeModel

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (D E : SchemeModel X) [IsAffine S] (hX : IsAlgebraicStack.{0,w} B S hS X.val)

include hX

/-- The property that the joint relation is proper is intrinsic. -/
theorem proper_endpoints_iff :
    AlgebraicGeometry.IsProper (endpoints D.schemes.derealization).hom ↔
      AlgebraicGeometry.IsProper (endpoints E.schemes.derealization).hom := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ :=
    AtlasSpace.exists_sft_link D.presentation D.schemes E.presentation E.schemes hX
  let R := AlgebraicGeometry.GroupoidScheme.restrict D.schemes.derealization p
  have := restriction_smooth R
  have := restriction_surjective R
  have := e.second_smooth
  have := e.second_surjective
  exact (Groupoid.proper_endpoints_iff R.hom (restrictionFullyFaithful R)).symm.trans
    (Groupoid.proper_endpoints_iff e.second e.secondFullyFaithful)

/-- The analytic orbit spaces of two scheme presentations of one
algebraic stack are homeomorphic. -/
theorem nonempty_orbitHomeomorph (s : S.pt ℂ) :
    Nonempty (Orbit D.schemes.derealization s ≃ₜ Orbit E.schemes.derealization s) := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ :=
    AtlasSpace.exists_sft_link D.presentation D.schemes E.presentation E.schemes hX
  let R := AlgebraicGeometry.GroupoidScheme.restrict D.schemes.derealization p
  have := restriction_smooth R
  have := restriction_surjective R
  have := e.second_smooth
  have := e.second_surjective
  exact ⟨(Groupoid.orbitHomeomorph R.hom (restrictionFullyFaithful R) s).symm.trans
    (Groupoid.orbitHomeomorph e.second e.secondFullyFaithful s)⟩

end StackMHS.SchemeModel

namespace StackMHS.DMStack

variable {B : BigFppfSite.{0}} {hS : B.Contains (Sp ℂ)}
    (X : DMStack.{w} B (Sp ℂ) hS)
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS (structureMorphism B (Sp ℂ) hS X.obj.algebraicStack))
    (D : SchemeModel X.obj.stack)

include hp in
/-- For every SFT presentation of a proper DM stack over ℂ, the
endpoint morphism is proper and the analytic orbit space is compact. -/
theorem properOrbitModel :
    AlgebraicGeometry.IsProper (endpoints D.schemes.derealization).hom ∧
      CompactSpace (Orbit D.schemes.derealization (Sp.pt (RingHom.id ℂ))) := by
  obtain ⟨E, -, -, -, hpr, hc, -⟩ := exists_properOrbitModel X hp
  obtain ⟨i⟩ := E.nonempty_orbitHomeomorph D X.obj.algebraic (Sp.pt (RingHom.id ℂ))
  exact ⟨(E.proper_endpoints_iff D X.obj.algebraic).mp hpr, i.compactSpace⟩

end StackMHS.DMStack
