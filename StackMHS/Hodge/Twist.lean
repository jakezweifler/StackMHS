module

public import StackMHS.Hodge.Tate

/-!
# Rational Tate twists

Use the rational generator of ℚ(m) to keep the underlying vector space fixed.
Both Hodge indices decrease by m and weights decrease by 2m. These conventions
agree with `MHS.tate`. No comparison with a chosen complex period is needed.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]

/-- Tate twist by the integer `m`, with opposition from the shift lemma. -/
def twist (M : MHS U) (m : ℤ) : MHS U where
  W n := M.W (n + 2 * m)
  F p := M.F (p + m)
  opposed := by
    simpa only [show -m + -m = -(2 * m) by omega, sub_neg_eq_add] using
      M.opposed.shift (-m) (-m)

@[simp] theorem twist_W (M : MHS U) (m n : ℤ) : (M.twist m).W n = M.W (n + 2 * m) := rfl

@[simp] theorem twist_F (M : MHS U) (m p : ℤ) : (M.twist m).F p = M.F (p + m) := rfl

@[simp] theorem twist_zero (M : MHS U) : M.twist 0 = M := by
  apply MHS.ext <;> funext i <;> simp

@[simp] theorem twist_twist (M : MHS U) (a b : ℤ) :
    (M.twist a).twist b = M.twist (a + b) := by
  apply MHS.ext <;> funext i <;> simp only [twist_W, twist_F] <;> congr 1 <;> omega

@[simp] theorem twist_tate (a b : ℤ) : (tate a).twist b = tate (a + b) := by
  apply MHS.ext <;> funext i <;> simp only [twist_W, twist_F, tate_W, tate_F] <;>
    split_ifs <;> first | rfl | omega

theorem IsPure.twist {M : MHS U} {w : ℤ} (h : M.IsPure w) (m : ℤ) :
    (M.twist m).IsPure (w - 2 * m) :=
  ⟨fun i hi => h.below (i + 2 * m) (by omega), fun i hi => h.above (i + 2 * m) (by omega)⟩

namespace Hom

variable {M : MHS U} {N : MHS V} {P : MHS Z}

/-- Twist a morphism on both sides. -/
def twist (f : Hom M N) (m : ℤ) : Hom (M.twist m) (N.twist m) where
  toLinearMap := f.toLinearMap
  mapW n := f.mapW (n + 2 * m)
  mapF p := f.mapF (p + m)

@[simp] theorem twist_toLinearMap (f : Hom M N) (m : ℤ) :
    (f.twist m).toLinearMap = f.toLinearMap := rfl

@[simp] theorem twist_id (M : MHS U) (m : ℤ) : (id M).twist m = id (M.twist m) := rfl

@[simp] theorem twist_comp (g : Hom N P) (f : Hom M N) (m : ℤ) :
    (g.comp f).twist m = (g.twist m).comp (f.twist m) := rfl

end Hom

end StackMHS.MHS
