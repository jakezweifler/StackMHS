module

public import StackMHS.Duality.GermSchemeScalar
public import StackMHS.Duality.Filtered
public import StackMHS.Duality.GermSchemeProduct

/-!
# Testing Hodge compatibility of a pairing on a proper scheme

Injectivity is needed only in top relative degree. By scheme duality
in ordinary degree zero, any rational functional on the source of
this injection extends as integration against a degree-zero class.
That class acts on ordinary cohomology by a Hodge endomorphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped TensorProduct

namespace StackMHS.Betti

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable {U X D : SchFT ℂ} {f : D ⟶ X} {j : U ⟶ X} {d : ℕ}
    (p : SFT.PDPair f j d) {i m : ℤ} (e : i + m = 2 * (d : ℤ))
    {L : Type} [AddCommGroup L] [Module ℚ L]
    (v : L →ₗ[ℚ] relCohom ℚ (f.an b) (2*d)) (hv : Injective v) (τ : Module.Dual ℚ L)

include p hv in
theorem extend_functional :
    ∃ a : cohom ℚ (U.pt b) 0, ∀ z,
      dualPair (f.an b) (j.an b) d (zero_add (2*(d : ℤ))) a (v z) = τ z := by
  have hp := ((p.compactPair b).isInverse ℚ
    (X.mvFinite b) (D.mvFinite b) (zero_add (2*(d : ℤ)))).isPerfPair
  obtain ⟨a, ha⟩ := surjective_restrict_of_perfect hp v hv τ
  exact ⟨a, fun z => DFunLike.congr_fun ha z⟩

variable {H K : MHSCat.{0}} (a : MHS.Hom H.str (schemeMHS s i U))
    (r : MHS.Hom K.str (relativeMHS s m f))
    (c : H →ₗ[ℚ] K →ₗ[ℚ] L)
    (comm : ∀ x y, v (c x y) = supportCup (f.an b) (j.an b) e (a x) (r y))

include p hv comm in
/-- The compatibility test is a cohomological pullback identity. It imposes
no filtration condition on either the trace or the pairing on the left. -/
theorem exists_test_pairing :
    ∃ q : MHS.Hom (H.str.tensor K.str) (MHS.tate (-(d : ℤ))),
      ∀ x y, q (x ⊗ₜ[ℚ] y) = τ (c x y) := by
  obtain ⟨z,hz⟩ := extend_functional p v hv τ
  let t := (SchemeScalar.multiply U i z).comp a
  refine ⟨(relativePoincareMHS s p e).comp (t.tensor r), ?_⟩
  intro x y
  change relativePoincareMHS s p e (cupH (zero_add i) z (a x) ⊗ₜ[ℚ] r y) = _
  rw [relativePoincareMHS_apply, ← hz, comm, dualPair_apply, dualPair_apply,
    (p.compactPair b).toSupportPair.supportCup_assoc (zero_add i) e e]

end StackMHS.Betti
