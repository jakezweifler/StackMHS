module

public import StackMHS.Hodge.Deligne.MixedComplex
public import StackMHS.Hodge.Rational

/-!
# From a mixed diagram to a rational mixed Hodge structure

This criterion packages the conclusion of Deligne's mixed-complex argument.
The caller must supply the mixed diagram, comparison maps and identifications
of the weight, Hodge and conjugate images. The conjugate is fixed by the
rational form, not an independent filtration. Compare *Théorie de Hodge III*,
§8.1. No application to a particular scheme or stack is assumed here.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Deligne
open scoped TensorProduct

namespace StackMHS.MHS

variable {J : Type*} [Category* J]
  {A : ℤ → WDiag J} {L T C B : WDiag J}
  {f : ∀ p, A p ⟶ L} {t : T ⟶ L} {c d : T ⟶ C}
  {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Recognize a rational MHS from the cohomology images of a mixed diagram.
The comparison through `d` uses the canonical rational conjugation. -/
def ofMixedComplex (h : IsMixed f t c d) (I : Integrator J)
    (b : B ⟶ C) (hB : B.Positive) (hb : ∀ m, (b.gr m).Qiso)
    {n : ℤ} (e : (ℂ ⊗[ℚ] V) ≃+ I.H n B.tot)
    (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hw : ∀ w x, x ∈ (W w).baseChange ℂ ↔ ∃ y, I.hmap (B.dec.inc w) n y = e x)
    (hp : ∀ p x z, I.hmap c.tot n z = I.hmap b.tot n (e x) →
      (x ∈ F p ↔ ∃ y, I.hmap (f p).tot n y = I.hmap t.tot n z))
    (hq : ∀ p x z, I.hmap d.tot n z = I.hmap b.tot n (e x) →
      (conjC V x ∈ F p ↔ ∃ y, I.hmap (f p).tot n y = I.hmap t.tot n z)) :
    MHS V where
  W := W
  F := F
  opposed := h.identify I b hB hb e hw hp hq

end StackMHS.MHS
