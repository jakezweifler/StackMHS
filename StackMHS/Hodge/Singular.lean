module

public import StackMHS.Hodge.Transport
public import StackMHS.Hodge.CellBounds
public import StackMHS.Hodge.ExactAt

/-!
# Rational MHS on singular cohomology of schemes and pairs

Transport the cell filtrations to the actual singular groups via
`Cell.singleB` and `Cell.pairB`. The underlying maps are definitionally
the singular pullbacks, projection and connecting map. In particular the
long exact sequence uses the sign of the singular mapping fiber.

The geometric comparison input is the same as for `Hodge.Cell`.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

section Finiteness

variable {S : Scheme.{0}} (s : S.pt ℂ) (i : ℤ) {X D : SFT S}

scoped instance finiteCohom (A : SFT S) :
    FiniteDimensional ℚ (cohom ℚ (A.pt s) i) :=
  (Cell.singleB s ℚ i A).finiteDimensional

scoped instance finiteRelCohom (u : D ⟶ X) :
    FiniteDimensional ℚ (relCohom ℚ (u.an s) i) :=
  (Cell.pairB s ℚ i u).finiteDimensional

end Finiteness

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {X Y D E : SchFT K}

/-- Mixed Hodge structure on singular cohomology of the complex points. -/
def singularMHS (A : SchFT K) : MHS (cohom ℚ (A.pt (Sp.pt s)) i) :=
  (cellMHS (Cell.single A) s i).transport (Cell.singleB (Sp.pt s) ℚ i A)

/-- Relative MHS, for the mapping fiber of a scheme map. -/
def relativeMHS (u : D ⟶ X) : MHS (relCohom ℚ (u.an (Sp.pt s)) i) :=
  (cellMHS (Cell.pair u) s i).transport (Cell.pairB (Sp.pt s) ℚ i u)

def singleIso (A : SchFT K) :
    (schemeFunctor s i).obj (op A) ≅ MHSCat.of (singularMHS s i A) :=
  MHS.transportIso _ (Cell.singleB (Sp.pt s) ℚ i A)

def pairIso (u : D ⟶ X) :
    MHSCat.of (cellMHS (Cell.pair u) s i) ≅ MHSCat.of (relativeMHS s i u) :=
  MHS.transportIso _ (Cell.pairB (Sp.pt s) ℚ i u)

/-- Ordinary pullback on singular cohomology. -/
def singularPull (f : X ⟶ Y) : MHS.Hom (singularMHS s i Y) (singularMHS s i X) :=
  (cellPull s i (Cell.singleMap f)).transport _ _
    (pullH ℚ (f.an (Sp.pt s)) i) (Cell.singleB_pullB (Sp.pt s) ℚ i f)

@[simp] theorem singularPull_toLinearMap (f : X ⟶ Y) :
    (singularPull s i f).toLinearMap = pullH ℚ (f.an (Sp.pt s)) i := rfl

/-- Pullback for a commutative square of maps of schemes. -/
def relativePull (u : D ⟶ X) (v : E ⟶ Y) (f : X ⟶ Y) (g : D ⟶ E)
    (w : g ≫ v = u ≫ f) : MHS.Hom (relativeMHS s i v) (relativeMHS s i u) :=
  (cellPull s i (Cell.pairMap u v g f w)).transport _ _
    (relPullH ℚ _ _ _ _ (SFT.Hom.anSquare (Sp.pt s) w) i)
    (Cell.pairB_pullB (Sp.pt s) ℚ i u v g f w)

@[simp] theorem relativePull_toLinearMap (u : D ⟶ X) (v : E ⟶ Y)
    (f : X ⟶ Y) (g : D ⟶ E) (w : g ≫ v = u ≫ f) :
    (relativePull s i u v f g w).toLinearMap =
      relPullH ℚ _ _ _ _ (SFT.Hom.anSquare (Sp.pt s) w) i := rfl

/-- The map from relative to ordinary cohomology. -/
def relativeProjection (u : D ⟶ X) :
    MHS.Hom (relativeMHS s i u) (singularMHS s i X) :=
  (cellPull s i (Cell.inCone (Cell.singleMap u))).transport _ _
    (πH ℚ (u.an (Sp.pt s)) i) (fun x => (Cell.πH_pairB (Sp.pt s) ℚ u i x).symm)

/-- The connecting map of the pair. -/
def relativeDelta (u : D ⟶ X) {j : ℤ} (h : i + 1 = j) :
    MHS.Hom (singularMHS s i D) (relativeMHS s j u) :=
  (cellDelta s i (Cell.singleMap u) h).transport _ _
    (δH ℚ (u.an (Sp.pt s)) h) (Cell.pairB_δB (Sp.pt s) ℚ u h)

theorem singularMHS_pure (A : SchFT K) [Smooth A.π] [IsProjective A.π] :
    (singularMHS s i A).IsPure i :=
  (smoothProjective_pure s i A).transport _

theorem singularMHS_zero (A : SchFT K) :
    singularMHS s 0 A = h0 (A.pt (Sp.pt s)) := by
  unfold singularMHS
  rw [scheme_zero_eq]
  exact MHS.transport_eq_of_hom _ _ (compareH0 (Sp.pt s) A) rfl

end StackMHS.Betti
