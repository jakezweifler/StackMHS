module

public import StackMHS.Hodge.Pairing

/-!
# Adjoint morphisms for perfect Tate pairings

A morphism on compact supports has a unique adjoint on ordinary
cohomology once the appropriate perfect pairings are given. The
construction already takes place in rational mixed Hodge structures.
The adjoint here is algebraic. Identifying it with a geometrically
defined trace remains a separate question.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS.Hom

variable {U V U' V' U'' V'' : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup U''] [Module ℚ U''] [FiniteDimensional ℚ U'']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']
  {M : MHS U} {N : MHS V} {M' : MHS U'} {N' : MHS V'} {M'' : MHS U''} {N'' : MHS V''}
  {m : ℤ} (p : Hom (M.tensor N) (tate m)) (p' : Hom (M'.tensor N') (tate m))
  (p'' : Hom (M''.tensor N'') (tate m))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
  (hp' : (TensorProduct.curry p'.toLinearMap).IsPerfPair)
  (hp'' : (TensorProduct.curry p''.toLinearMap).IsPerfPair)
  (g : Hom N' N) (g' : Hom N'' N')

/-- Lift the algebraic adjoint to a morphism of mixed Hodge structures.
Only the target pairing needs to be perfect. -/
def tateAdjoint : Hom M M' :=
  (p'.curryTateInv hp').comp (p.pairRestrict g)

@[simp] theorem tateAdjoint_pair (x : U) (y : V') :
    p' (p.tateAdjoint p' hp' g x ⊗ₜ[ℚ] y) = p (x ⊗ₜ[ℚ] g y) := by
  change (p'.curryTate.comp (p'.curryTateInv hp')) (p.pairRestrict g x) y = _
  rw [p'.curryTate_comp]
  rfl

include hp' in
theorem tateAdjoint_ext {a b : Hom M M'}
    (h : ∀ x y, p' (a x ⊗ₜ[ℚ] y) = p' (b x ⊗ₜ[ℚ] y)) : a = b := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  apply hp'.bijective_left.injective
  exact LinearMap.ext (h x)

theorem tateAdjoint_unique (a : Hom M M')
    (h : ∀ x y, p' (a x ⊗ₜ[ℚ] y) = p (x ⊗ₜ[ℚ] g y)) : a = p.tateAdjoint p' hp' g := by
  exact p'.tateAdjoint_ext hp' fun x y => (h x y).trans (p.tateAdjoint_pair p' hp' g x y).symm

@[simp] theorem tateAdjoint_id : p.tateAdjoint p hp (id N) = id M :=
  (p.tateAdjoint_unique p hp (id N) (id M) (fun _ _ => rfl)).symm

theorem tateAdjoint_comp :
    (p'.tateAdjoint p'' hp'' g').comp (p.tateAdjoint p' hp' g) =
      p.tateAdjoint p'' hp'' (g.comp g') := by
  apply p.tateAdjoint_unique
  intro x y
  rw [comp_apply, comp_apply, tateAdjoint_pair, tateAdjoint_pair]

/-- For inverse maps preserving the pairings, the algebraic adjoint
coincides with the forward map. -/
theorem tateAdjoint_of_isometry (f : Hom M M') (a : Hom N N')
    (ha : a.comp g = id N')
    (he : ∀ x y, p' (f x ⊗ₜ[ℚ] a y) = p (x ⊗ₜ[ℚ] y)) :
    p.tateAdjoint p' hp' g = f := by
  symm
  apply p.tateAdjoint_unique
  intro x y
  have h := he x (g y)
  rw [← comp_apply, ha] at h
  exact h

end StackMHS.MHS.Hom
