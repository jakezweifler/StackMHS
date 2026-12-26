module

public import StackMHS.Descent.AtlasSpacePoints
public import StackMHS.Descent.AtlasIndependence
public import StackMHS.Geometry.AtlasShrink

/-!
# Existence of common scheme refinements of two stack presentations

For two Stacks 04TI presentations of the same algebraic stack with
objects and arrows represented by schemes, take an étale atlas of the
2-fibre product of the charts. The result has smooth surjective maps
to both object schemes and a link over the identity. When the base is
affine and the object schemes are separated and of finite type, the
common refinement may itself be chosen separated and of finite type.
No quasi-compactness of the diagonal is required.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe w

namespace StackMHS.Descent.AtlasSpace

open AtlasPoints
open scoped StackMHS.Descent.StackPresentation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS X.val) (E : SchemePresentation Q.groupoid)

/-- The scheme atlas of the space of isomorphisms gives a common refinement. -/
theorem exists_link (hX : IsAlgebraicStack.{0,w} B S hS X.val) :
    ∃ (W : Over S) (hW : B.Contains W.left)
      (p : W ⟶ D.derealization.objects) (q : W ⟶ E.derealization.objects),
      Smooth p.left ∧ Surjective p.left ∧ Smooth q.left ∧ Surjective q.left ∧
      Nonempty (Link P D Q E hW p q) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := represented P Q hX
  obtain ⟨V, b, hb, hb'⟩ := hF.exists_atlas
  let W := (siteToOver B hS).obj V
  have hW : B.Contains W.left := V.left.property
  exact ⟨W, hW, cover D (fst P Q e) hW b, cover E (snd P Q e) hW b,
    cover_smooth D _ hW b (fst_smooth P Q e hX hF) hb',
    cover_surjective D _ hW b (fst_surjective P Q e hX hF) hb,
    cover_smooth E _ hW b (snd_smooth P Q e hX hF) hb',
    cover_surjective E _ hW b (snd_surjective P Q e hX hF) hb,
    nonempty_link P D Q E hW e b⟩

/-- Over an affine base, SFT object schemes admit an SFT common refinement.
The arrow schemes need no finiteness hypothesis for the existence statement. -/
theorem exists_sft_link [IsAffine S] [IsSFT D.objects.hom] [IsSFT E.objects.hom]
    (hX : IsAlgebraicStack.{0,w} B S hS X.val) :
    ∃ (W : Over S) (hW : B.Contains W.left)
      (p : W ⟶ D.derealization.objects) (q : W ⟶ E.derealization.objects),
      IsSFT W.hom ∧ Smooth p.left ∧ Surjective p.left ∧ Smooth q.left ∧ Surjective q.left ∧
      Nonempty (Link P D Q E hW p q) := by
  obtain ⟨W, hW, p, q, hp, hp', hq, hq', ⟨e⟩⟩ := exists_link P D Q E hX
  obtain ⟨T, j, hT, ht, hf, hf', hg, hg'⟩ := AtlasShrink.exists_sft B hS hW p q
  exact ⟨T, hT, j ≫ p, j ≫ q, ht, hf, hf', hg, hg', ⟨e.reindex hT j⟩⟩

end StackMHS.Descent.AtlasSpace
