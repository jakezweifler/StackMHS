module

public import StackMHS.Hodge.Category
public import StackMHS.Hodge.Pairing

/-!
# Perfect pairings on the images of adjoint projectors

Restrict a perfect pairing to two retracts. A vector in the first retract
pairs with any vector just as it pairs with the projection to the second
retract. This proves nondegeneracy in each slot.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace StackMHS.MHSCat

variable {U V X Y : MHSCat.{0}} {m : ℤ}
    (p : MHS.Hom (U.str.tensor V.str) (MHS.tate m))
    (i : X ⟶ U) (r : U ⟶ X) (j : Y ⟶ V) (s : V ⟶ Y)
    (hi : i ≫ r = 𝟙 _) (hj : j ≫ s = 𝟙 _)
    (adj : ∀ (x : U) (y : V),
      p (hom (r ≫ i) x ⊗ₜ[ℚ] y) = p (x ⊗ₜ[ℚ] hom (s ≫ j) y))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

include hi adj hp in
private theorem retract_injective :
    Function.Injective (TensorProduct.curry (p.comp ((hom i).tensor (hom j))).toLinearMap) := by
  have hri (x : X) : hom r (hom i x) = x := by
    change hom (i ≫ r) x = x
    rw [hi]; rfl
  have hev (x : X) (y : V) :
      p (hom i x ⊗ₜ[ℚ] y) = p (hom i x ⊗ₜ[ℚ] hom j (hom s y)) := by
    have h := adj (hom i x) y
    change p (hom i (hom r (hom i x)) ⊗ₜ[ℚ] y) = _ at h
    rw [hri] at h
    exact h
  intro x z e
  apply (show Function.LeftInverse (hom r) (hom i) from hri).injective
  apply hp.bijective_left.injective
  apply LinearMap.ext
  intro y
  change p (hom i x ⊗ₜ[ℚ] y) = p (hom i z ⊗ₜ[ℚ] y)
  rw [hev, hev z]
  exact DFunLike.congr_fun e (hom s y)

include hi hj adj hp in
theorem perfect_on_retracts :
    (TensorProduct.curry (p.comp ((hom i).tensor (hom j))).toLinearMap).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective (retract_injective p i r j s hi adj hp)
  exact retract_injective p.flipPairing j s i r hj
    (fun y x => (adj x y).symm) (p.isPerfPair_flipPairing hp)

end StackMHS.MHSCat
