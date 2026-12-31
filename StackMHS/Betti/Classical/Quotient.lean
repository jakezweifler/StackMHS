/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Quotient.lean,
Git blob 07f07df6233d2b0e004eed23672d9a9712f0a23c.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import StackMHS.Betti.Classical.Basic
public import Mathlib.Algebra.Module.LinearMap.Rat
public import StackMHS.Hodge.Cx.Semi

/-!
# Comparing cochain complexes in different universes

The mathlib complex is indexed by ℕ and the Betti complex by ℤ. In degree zero
the incoming mathlib map is zero by shape. On the other side we use vanishing
of the degree −1 cochains. All other degrees use the commuting squares.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.CochainComparison

universe u v

variable (K : CochainComplex (ModuleCat.{u} ℚ) ℕ) (L : Cx.{v})
    (e : ∀ n : ℕ, K.X n ≃+ L.E (n : ℤ))
    (comm : ∀ (n : ℕ) (x : K.X n),
      e (n+1) (K.d n (n+1) x) = L.d (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm) (e n x))

include comm in
theorem cycle_iff (n : ℕ) (x : K.X n) :
    x ∈ LinearMap.ker (K.sc n).g.hom ↔ L.Cycle (e n x) := by
  rw [Cx.cycle_iff (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm), ← comm]
  change K.d n ((ComplexShape.up ℕ).next n) x = 0 ↔ _
  rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl),
    map_eq_zero_iff _ (e (n+1)).injective]

include comm in
theorem boundary_iff (neg : Subsingleton (L.E (-1))) (n : ℕ) (x : K.X n) :
    (∃ y, (K.sc n).f y = x) ↔ L.Bdry (e n x) := by
  change (∃ y, K.d ((ComplexShape.up ℕ).prev n) n y = x) ↔ _
  cases n with
  | zero =>
    rw [K.shape _ 0 (by change ¬ _ + 1 = (0 : ℕ); omega),
      Cx.bdry_iff (show (-1 : ℤ) + 1 = ↑(0 : ℕ) by decide)]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨0, by simp⟩
    · rintro ⟨y, hy⟩
      rw [Subsingleton.elim y 0, map_zero] at hy
      exact ⟨0, (map_eq_zero_iff _ (e 0).injective).mp hy.symm |>.symm⟩
  | succ n =>
    rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl),
      Cx.bdry_iff (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm)]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e n y, (comm n y).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := (e n).surjective z
      exact ⟨y, (e (n+1)).injective ((comm n y).trans hz)⟩

variable [L.Scalar ℚ]

/-- Send a mathlib cocycle to the class of its image. -/
def onCycles (n : ℕ) : LinearMap.ker (K.sc n).g.hom →ₗ[ℚ] L.H (n : ℤ) :=
  let f : LinearMap.ker (K.sc n).g.hom →+ L.H (n : ℤ) :=
    { toFun := fun x => L.cl (e n x.val)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [Submodule.coe_add, map_add, Cx.cl_add
          ((cycle_iff K L e comm n x.val).mp x.property)
          ((cycle_iff K L e comm n y.val).mp y.property)] }
  f.toRatLinearMap

theorem onCycles_surjective (n : ℕ) : Function.Surjective (onCycles K L e comm n) := by
  intro a
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  obtain ⟨z, rfl⟩ := (e n).surjective x
  exact ⟨⟨z, (cycle_iff K L e comm n z).mpr hx⟩, rfl⟩

theorem onCycles_ker (neg : Subsingleton (L.E (-1))) (n : ℕ) :
    LinearMap.range (K.sc n).moduleCatToCycles = LinearMap.ker (onCycles K L e comm n) := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ L.cl (e n x.val) = 0
  rw [Cx.cl_eq_zero ((cycle_iff K L e comm n x.val).mp x.property),
    ← boundary_iff K L e comm neg]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

def equiv (neg : Subsingleton (L.E (-1))) (n : ℕ) :
    K.homology n ≃ₗ[ℚ] L.H (n : ℤ) :=
  (K.sc n).moduleCatHomologyIso.toLinearEquiv.trans
    ((Submodule.quotEquivOfEq _ _ (onCycles_ker K L e comm neg n)).trans
      ((onCycles K L e comm n).quotKerEquivOfSurjective (onCycles_surjective K L e comm n)))

end StackMHS.CochainComparison
