module

public import StackMHS.Descent.AtlasExistence

/-!
# Canonical change of groupoid presentation of an algebraic stack

Over an affine base, two scheme models of Stacks groupoid presentations
with separated finite-type schemes of objects and arrows canonically
determine isomorphic objects of the localized category. No common chart
is required as input. The isomorphism is characterized by its value on
every common chart, so neither the choice nor the chart matters.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Stack
open GroupoidInAlgebraicSpaces (SchemePresentation)
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.AtlasSpace

open AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS X.val) (E : SchemePresentation Q.groupoid)
    (R : GroupoidPresentation B S hS X.val) (F : SchemePresentation R.groupoid)
    [IsAffine S] [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom]
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom]
    (hX : IsAlgebraicStack.{0,w} B S hS X.val)

abbrev localizedModel :=
  (Presentation.project S).obj (Presentation.of D.derealization)

include hX in
theorem exists_canonicalIso :
    ∃ i : localizedModel Q E ≅ localizedModel P D,
      ∀ {W : Over S} {hW : B.Contains W.left} {p : W ⟶ D.derealization.objects}
        {q : W ⟶ E.derealization.objects} [IsSFT W.hom] [Smooth p.left] [Surjective p.left]
        [Smooth q.left] [Surjective q.left] (e : Link P D Q E hW p q), i = e.modelIso := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ := exists_sft_link P D Q E hX
  exact ⟨e.modelIso, fun e' => e.modelIso_eq e'⟩

/-- The canonical change of presentation, oriented for pullback. -/
def canonicalIso : localizedModel Q E ≅ localizedModel P D :=
  (exists_canonicalIso P D Q E hX).choose

theorem canonicalIso_eq {W : Over S} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    [IsSFT W.hom] [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]
    (e : Link P D Q E hW p q) : canonicalIso P D Q E hX = e.modelIso :=
  (exists_canonicalIso P D Q E hX).choose_spec e

@[simp] theorem canonicalIso_self : canonicalIso P D P D hX = Iso.refl _ := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ := exists_sft_link P D P D hX
  exact (canonicalIso_eq P D P D hX e).trans e.modelIso_self

theorem canonicalIso_symm : (canonicalIso P D Q E hX).symm = canonicalIso Q E P D hX := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ := exists_sft_link P D Q E hX
  rw [canonicalIso_eq P D Q E hX e, canonicalIso_eq Q E P D hX e.symm, e.modelIso_symm]

theorem canonicalIso_trans :
    canonicalIso Q E R F hX ≪≫ canonicalIso P D Q E hX = canonicalIso P D R F hX := by
  obtain ⟨W, hW, p, q, ht, hp, hps, hq, hqs, ⟨e⟩⟩ := exists_sft_link P D Q E hX
  obtain ⟨W', hW', p', q', ht', hp', hps', hq', hqs', ⟨e'⟩⟩ := exists_sft_link Q E R F hX
  obtain ⟨T, hT, u, v, hu, hv, hx, hy, hz, ⟨e''⟩⟩ := exists_sft_link P D R F hX
  rw [canonicalIso_eq P D Q E hX e, canonicalIso_eq Q E R F hX e',
    canonicalIso_eq P D R F hX e'']
  exact e.modelIso_trans e' e''

end StackMHS.Descent.AtlasSpace
