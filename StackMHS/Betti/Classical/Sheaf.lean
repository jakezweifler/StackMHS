module

public import StackMHS.Betti.Classical.Naturality
public import StackMHS.Betti.SheafComparison

/-!
# Singular cohomology and derived sections of the constant sheaf

This comparison uses the topological site of the space. The sheaf side is
the cohomology of derived sections of the constant rational complex in degree
zero, using the ported `CxSh` construction. The regularity theorem for complex
fibers is proved in `StackMHS.Betti.Finiteness`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Singular

/-- The singular-to-sheaf map on a space satisfying the Betti regularity conditions. -/
def constantSheafEquiv (X : TopCat.{0}) (h : BettiRegular X) (n : ℕ) :
    HsingQ X n ≃ₗ[ℚ] sheafCohom ℚ X n :=
  (cohomEquiv X n).trans
    (LinearEquiv.ofBijective (betSh ℚ X n).toRatLinearMap h.bijective_betSh)

/-- Naturality uses the sheaf pullback induced by the same continuous map. -/
theorem constantSheafEquiv_natural {X Y : TopCat.{0}} (hX : BettiRegular X)
    (hY : BettiRegular Y) (f : X ⟶ Y) (n : ℕ) (x : HsingQ Y n) :
    constantSheafEquiv X hX n (pull f n x) =
      (sheafPull ℚ f.hom).H n (constantSheafEquiv Y hY n x) := by
  change betSh ℚ X n (cohomEquiv X n (pull f n x)) =
    (sheafPull ℚ f.hom).H n (betSh ℚ Y n (cohomEquiv Y n x))
  rw [cohomEquiv_natural]
  exact (hX.betSh_eq ..).mpr ((hY.zig_betSh _).pull f.hom)

variable {S : Scheme.{0}} (s : S.pt ℂ)

/-- For a separated finite-type complex fiber the needed regularity is automatic. -/
def fiberSheafEquiv (X : SFT S) (n : ℕ) :
    HsingQ (TopCat.of (X.pt s)) n ≃ₗ[ℚ] sheafCohom ℚ (X.pt s) n :=
  constantSheafEquiv _ (X.bettiRegular s) n

theorem fiberSheafEquiv_natural {X Y : SFT S} (f : X ⟶ Y) (n : ℕ)
    (x : HsingQ (TopCat.of (Y.pt s)) n) :
    fiberSheafEquiv s X n (pull (TopCat.ofHom (f.an s)) n x) =
      (sheafPull ℚ (f.an s)).H n (fiberSheafEquiv s Y n x) :=
  constantSheafEquiv_natural (X.bettiRegular s) (Y.bettiRegular s) (TopCat.ofHom (f.an s)) n x

end StackMHS.Singular
