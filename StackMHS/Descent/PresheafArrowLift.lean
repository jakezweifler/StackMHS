module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Yoneda

/-!
# Full faithfulness in a diagram of presheaves

For a Cartesian square on arrows over pairs of objects, apply Yoneda
to lift an arrow with two prescribed endpoints, uniquely. This is the
test for the first clause of Stacks 046T on any representable.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace StackMHS.Descent.Groupoid

theorem presheaf_arrow_lift {C : Type u} [Category.{v} C]
    {O A O' A' : Cᵒᵖ ⥤ Type v} [HasBinaryProduct O O] [HasBinaryProduct O' O']
    {s t : A ⟶ O} {s' t' : A' ⟶ O'} {r : A ⟶ A'} {o : O ⟶ O'}
    (h : IsPullback r (prod.lift s t) (prod.lift s' t') (prod.map o o))
    (T : C) (x y : O.obj (op T)) (k : A'.obj (op T))
    (hs : s'.app (op T) k = o.app (op T) x) (ht : t'.app (op T) k = o.app (op T) y) :
    ∃! p : A.obj (op T), s.app (op T) p = x ∧ t.app (op T) p = y ∧ r.app (op T) p = k := by
  have hc : yonedaEquiv.symm k ≫ prod.lift s' t' =
      prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) ≫ prod.map o o := by
    apply prod.hom_ext <;> simp [yonedaEquiv_symm_naturality_right, hs, ht]
  obtain ⟨p, pr, pp⟩ := h.exists_lift _ _ hc
  have ps : p ≫ s = yonedaEquiv.symm x := by simpa using congrArg (· ≫ prod.fst) pp
  have pt : p ≫ t = yonedaEquiv.symm y := by simpa using congrArg (· ≫ prod.snd) pp
  refine ⟨yonedaEquiv p, ?_, ?_⟩
  · simp [← yonedaEquiv_comp, ps, pt, pr]
  · rintro q ⟨qs, qt, qr⟩
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply h.hom_ext
    · rw [pr, yonedaEquiv_symm_naturality_right, qr]
    · apply prod.hom_ext <;> simp [ps, pt, yonedaEquiv_symm_naturality_right, qs, qt]

/-- Transport the criterion along identifications of the four sets of
points. No compatibility of these identifications with other objects of
the site is needed. -/
theorem arrow_lift_equiv
    {U R V A U' R' V' A' : Type*}
    {s t : R → U} {s' t' : A → V} {r : R → A} {o : U → V}
    {d c : R' → U'} {d' c' : A' → V'} {r' : R' → A'} {o' : U' → V'}
    (h : ∀ (x y : U) (k : A), s' k = o x → t' k = o y →
      ∃! p : R, s p = x ∧ t p = y ∧ r p = k)
    (u : U ≃ U') (w : R ≃ R') (v : V ≃ V') (a : A ≃ A')
    (hs : ∀ p, d (w p) = u (s p)) (ht : ∀ p, c (w p) = u (t p))
    (hs' : ∀ p, d' (a p) = v (s' p)) (ht' : ∀ p, c' (a p) = v (t' p))
    (hr : ∀ p, a (r p) = r' (w p)) (ho : ∀ p, v (o p) = o' (u p))
    (x y : U') (k : A') (ks : d' k = o' x) (kt : c' k = o' y) :
    ∃! p : R', d p = x ∧ c p = y ∧ r' p = k := by
  obtain ⟨p, ⟨ps, pt, pm⟩, uniq⟩ :=
    h (u.symm x) (u.symm y) (a.symm k)
      (by apply v.injective; simp [← hs', ho, ks])
      (by apply v.injective; simp [← ht', ho, kt])
  refine ⟨w p, by simp [hs, ht, ← hr, ps, pt, pm], ?_⟩
  rintro z ⟨zs, zt, zm⟩
  apply w.symm.injective
  rw [Equiv.symm_apply_apply]
  exact uniq _ ⟨u.injective (by simp [← hs, zs]), u.injective (by simp [← ht, zt]),
    a.injective (by simp [hr, zm])⟩

end StackMHS.Descent.Groupoid
