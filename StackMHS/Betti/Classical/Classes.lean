module

public import StackMHS.Betti.Classical.Quotient

/-!
# Naturality of the cochain comparison

Compute the quotient isomorphism on actual classes. This lets us compare
two independently defined maps on cohomology, including in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.CochainComparison

universe u v

variable (K : CochainComplex (ModuleCat.{u} ℚ) ℕ) (L : Cx.{v}) [L.Scalar ℚ]
    (e : ∀ n : ℕ, K.X n ≃+ L.E (n : ℤ))
    (comm : ∀ (n : ℕ) (x : K.X n),
      e (n+1) (K.d n (n+1) x) = L.d (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm) (e n x))
    (neg : Subsingleton (L.E (-1))) (n : ℕ)

theorem equiv_π (x : K.cycles n) :
    equiv K L e comm neg n (K.homologyπ n x) = L.cl (e n (K.iCycles n x)) := by
  let S := K.sc n
  have h := ConcreteCategory.congr_hom S.π_moduleCatCyclesIso_hom x
  have hi := ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  rw [ModuleCat.comp_apply] at hi
  unfold equiv
  simp only [LinearEquiv.trans_apply]
  change S.moduleCatHomologyIso.hom (S.homologyπ x) = _ at h
  rw [show S.moduleCatHomologyIso.toLinearEquiv (K.homologyπ n x) =
      S.moduleCatHomologyIso.hom (S.homologyπ x) from rfl]
  rw [h]
  change L.cl (e n (S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom x))) = _
  rw [hi]
  rfl

omit [L.Scalar ℚ] in
include comm in
theorem cycle_iCycles (x : K.cycles n) : L.Cycle (e n (K.iCycles n x)) := by
  apply (cycle_iff K L e comm n _).mp
  exact ConcreteCategory.congr_hom (K.sc n).iCycles_g x

variable (K' : CochainComplex (ModuleCat.{u} ℚ) ℕ) (L' : Cx.{v}) [L'.Scalar ℚ]
    (e' : ∀ n : ℕ, K'.X n ≃+ L'.E (n : ℤ))
    (comm' : ∀ (n : ℕ) (x : K'.X n),
      e' (n+1) (K'.d n (n+1) x) =
        L'.d (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm) (e' n x))
    (neg' : Subsingleton (L'.E (-1)))

/-- Compatibility in degree `n` follows from the square of cochains in that degree. -/
theorem equiv_natural (f : K ⟶ K') (g : L ⟶ₖ L')
    (sq : ∀ x, e' n (f.f n x) = g.f (n:ℤ) (e n x)) (a : K.homology n) :
    equiv K' L' e' comm' neg' n (HomologicalComplex.homologyMap f n a) =
      g.H (n:ℤ) (equiv K L e comm neg n a) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
  have hp := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) x
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) x
  simp only [ModuleCat.comp_apply] at hp hi
  rw [hp, equiv_π, equiv_π, hi, sq, Cx.Hom.H_cl _ (cycle_iCycles K L e comm n x)]

end StackMHS.CochainComparison
