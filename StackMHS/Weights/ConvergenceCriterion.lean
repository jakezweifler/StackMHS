module

public import StackMHS.Weights.ConvergenceCellSimplicialNaturality

/-!
# Detecting comparison isomorphisms by row cohomology

With pure rows, the E₂ terms on a diagonal give all weight grades. A map
on total cohomology is therefore an isomorphism exactly when the E₁ map
induces an isomorphism on homology at each position of that diagonal.
For levelwise smooth projective schemes this detects Betti equivalences
using the full alternating coface complexes.

In the smooth quasi-projective case the corresponding equivalence holds
for W₀ and the cohomology of the simplicial path components.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

universe u

namespace StackMHS.Weights

private theorem isIso_iff_of_natural {C : Type*} [Category* C] {A B D E : C} (s : A ≅ D)
    (t : B ≅ E) (f : A ⟶ B) (g : D ⟶ E) (h : f ≫ t.hom = s.hom ≫ g) :
    IsIso f ↔ IsIso g := by
  rw [← isIso_comp_right_iff f t.hom, h, isIso_comp_left_iff]

section General

open MHSCat

variable {E F : CohomologicalSpectralSequenceNat MHSCat.{u} 1} {n : ℕ}
  {H H' : MHSCat.{u}} {A : Abutment E n H} {B : Abutment F n H'}
  (φ : A.Hom B) (h : PureRows E) (h' : PureRows F)

include h h' in
theorem Abutment.Hom.isIso_iff_diagonal :
    IsIso φ.abutment.hom ↔ ∀ q : ℕ, q ≤ n → QuasiIsoAt (φ.pages.hom 1) (diagonal n q) := by
  rw [grWeight_jointlyReflectIsomorphisms.isIso_iff]
  have e (q : ℕ) (hq : q ≤ n) :
      QuasiIsoAt (φ.pages.hom 1) (diagonal n q) ↔ IsIso ((grWeight q).map φ.abutment.hom) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).trans
      (isIso_iff_of_natural _ _ _ _ (A.grWeightIso_naturality B φ h h' q hq))
  constructor
  · exact fun ha q hq => (e q hq).mpr (ha q)
  · intro hd i
    by_cases hi : i < 0 ∨ (n : ℤ) < i
    · exact (A.grWeight_zero_outside h i hi).isIso (B.grWeight_zero_outside h' i hi) _
    · lift i to ℕ using (show 0 ≤ i by omega)
      exact (e i (by omega)).mp (hd i (by omega))

end General

namespace SimplicialTower

variable {K : Type} [Field K] [Geo.Mixed] {l n : ℕ} (s : K →+* ℂ)
  {X Y : SimplicialObject (SchFT K)} (f : X ⟶ Y)
  (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (sm' : ∀ p : ℕ, p ≤ l → Smooth (X _⦋p⦌).π)

section Projective

variable (pr : ∀ p : ℕ, p ≤ l → IsProjective (Y _⦋p⦌).π)
  (pr' : ∀ p : ℕ, p ≤ l → IsProjective (X _⦋p⦌).π) (h : n < l)

include sm sm' pr pr' h in
/-- Pullback on the stable cohomology object is invertible exactly when the
maps on cohomology of the rows in the corresponding diagonal are invertible. -/
theorem isIso_iff_rows :
    IsIso ((simplicialFunctor s n).map f.op) ↔
      ∀ q : ℕ, q ≤ n → QuasiIsoAt (rowPull s Y q f) (n - q) := by
  refine ((abutmentMap s f h).isIso_iff_diagonal (pureRows_of_smooth_projective s Y sm pr)
    (pureRows_of_smooth_projective s X sm' pr')).trans ?_
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  exact (isIso_iff_of_natural _ _ _ _ (rowHomologyIso_naturality s f (n - q) q
    (show n - q < l by omega))).symm

include sm sm' pr pr' h in
/-- Equivalent criterion in terms of the original rational linear map. -/
theorem bijective_iff_rows :
    Function.Bijective (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ n f) ↔
      ∀ q : ℕ, q ≤ n → QuasiIsoAt (rowPull s Y q f) (n - q) :=
  (simplicial_isIso_iff s n f).symm.trans (isIso_iff_rows s f sm sm' pr pr' h)

end Projective

/-- In all nonnegative degrees at once, the criterion is rowwise
quasi-isomorphism of the cosimplicial cohomology complexes. -/
theorem bijective_all_iff_rows
    (hy : ∀ p : ℕ, Smooth (Y _⦋p⦌).π) (hx : ∀ p : ℕ, Smooth (X _⦋p⦌).π)
    (pr : ∀ p : ℕ, IsProjective (Y _⦋p⦌).π)
    (pr' : ∀ p : ℕ, IsProjective (X _⦋p⦌).π) :
    (∀ i : ℕ, Function.Bijective (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ i f)) ↔
      ∀ q : ℕ, QuasiIso (rowPull s Y q f) := by
  have e (n : ℕ) := bijective_iff_rows s f (fun p _ => hy p) (fun p _ => hx p)
    (fun p _ => pr p) (fun p _ => pr' p) (Nat.lt_succ_self n)
  constructor
  · intro h q
    refine ⟨fun p => ?_⟩
    simpa only [Nat.add_sub_cancel] using (e (p + q)).mp (h (p + q)) q (by omega)
  · intro h n
    exact (e n).mpr fun q _ => (h q).quasiIsoAt _

section Smooth

variable (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π)
  (qp' : ∀ p : ℕ, p ≤ l → IsQuasiProjective (X _⦋p⦌).π) (h : n < l)

include sm sm' qp qp' h in
/-- The π₀ comparison detects exactly the comparison in weight zero. -/
theorem isIso_weightZero_iff_components :
    IsIso ((MHSCat.weight 0).map ((simplicialFunctor s n).map f.op)) ↔
      QuasiIsoAt (componentPull (Sp.pt s) f) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine (isIso_iff_of_reflects_iso _ MHSCat.forget).symm.trans ?_
  exact (isIso_iff_of_natural _ _ _ _
    (componentWeightZeroIso_naturality s f sm sm' qp qp' h)).symm

end Smooth

/-- An equivalence on Betti cohomology in every degree induces a
quasi-isomorphism on component cochains, assuming smooth quasi-projective levels. -/
theorem quasiIso_components_of_bijective
    (qp : ∀ p : ℕ, IsQuasiProjective (Y _⦋p⦌).π)
    (qp' : ∀ p : ℕ, IsQuasiProjective (X _⦋p⦌).π)
    (hy : ∀ p : ℕ, Smooth (Y _⦋p⦌).π)
    (hx : ∀ p : ℕ, Smooth (X _⦋p⦌).π)
    (hf : ∀ i : ℕ, Function.Bijective (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ i f)) :
    QuasiIso (componentPull (Sp.pt s) f) where
  quasiIsoAt i := (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (isIso_componentPull_of_bijective s f
      (fun p _ => hy p)
      (fun p _ => hx p)
      (fun p _ => qp p) (fun p _ => qp' p) (Nat.lt_succ_self i) (hf i))

end SimplicialTower

end StackMHS.Weights
