module

public import StackMHS.Geometry.Mixed
public import StackMHS.Geometry.ProjectiveModel
public import StackMHS.Hodge.ForgetSupport
public import StackMHS.Hodge.Triple
public import StackMHS.Hodge.CommonRefinement

/-!
# Geometric rational mixed Hodge structures

For a field with an embedding into ℂ, put rational mixed Hodge structures
on ordinary and relative singular cohomology of separated finite-type
schemes, compactly supported cohomology via compactifications, and the
stabilized cohomology of simplicial schemes.

The lower layers of the construction use the comparison proposition
`Geo.Mixed`. Here the proof from `Geometry.Mixed` discharges that input.
The public declarations in this file have no comparison hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialBetti

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {X Y D : SchFT K}

/-- The geometric MHS on singular cohomology of the complex fiber. -/
abbrev schemeMHS (X : SchFT K) : MHS (cohom ℚ (X.pt (Sp.pt s)) i) :=
  singularMHS s i X

/-- Its pullback is the usual singular pullback. -/
def schemePull (f : X ⟶ Y) : MHS.Hom (schemeMHS s i Y) (schemeMHS s i X) :=
  singularPull s i f

@[simp] theorem schemePull_linear (f : X ⟶ Y) :
    (schemePull s i f).toLinearMap = pullH ℚ (f.an (Sp.pt s)) i := rfl

/-- The geometric functor, valued in the actual rational cohomology groups. -/
abbrev schemeCohomology : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} := singularFunctor s i

theorem schemePull_strictW (f : X ⟶ Y) (n : ℤ) :
    ((schemeMHS s i Y).W n).map (pullH ℚ (f.an (Sp.pt s)) i) =
      LinearMap.range (pullH ℚ (f.an (Sp.pt s)) i) ⊓ (schemeMHS s i X).W n :=
  (schemePull s i f).strictW n

theorem schemePull_strictF (f : X ⟶ Y) (p : ℤ) :
    ((schemeMHS s i Y).F p).map ((pullH ℚ (f.an (Sp.pt s)) i).baseChange ℂ) =
      LinearMap.range ((pullH ℚ (f.an (Sp.pt s)) i).baseChange ℂ) ⊓ (schemeMHS s i X).F p :=
  (schemePull s i f).strictF p

theorem scheme_weights (X : SchFT K) :
    (schemeMHS s i X).W (-1) = ⊥ ∧ (schemeMHS s i X).W (2 * i) = ⊤ := by
  unfold schemeMHS singularMHS
  rw [MHS.transport_W, MHS.transport_W, cellMHS_nonnegative _ _ _ _ (by decide),
    scheme_upper s i X _ le_rfl, Submodule.map_bot, Submodule.map_top,
    LinearMap.range_eq_top.mpr (Cell.singleB (Sp.pt s) ℚ i X).surjective]
  exact ⟨rfl, rfl⟩

theorem scheme_smooth_lower (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π]
    (w : ℤ) (h : w < i) : (schemeMHS s i X).W w = ⊥ := by
  rw [schemeMHS, singularMHS, MHS.transport_W, smoothQuasiProjective_lower s i X w h,
    Submodule.map_bot]

theorem scheme_pure (X : SchFT K) [Smooth X.π] [IsProjective X.π] :
    (schemeMHS s i X).IsPure i := singularMHS_pure s i X

theorem scheme_degree_zero (X : SchFT K) :
    schemeMHS s 0 X = h0 (X.pt (Sp.pt s)) := singularMHS_zero s X

/-- The MHS of a pair. The arrow may be any map of schemes. -/
abbrev schemePair (u : D ⟶ X) : MHS (relCohom ℚ (u.an (Sp.pt s)) i) :=
  relativeMHS s i u

/-- Long exact sequence on actual weight subspaces. -/
theorem schemePair_weights (u : D ⟶ X) {j : ℤ} (h : i + 1 = j) (n : ℤ) :
    Function.Exact ((relativeProjection s i u).weightMap n) ((schemePull s i u).weightMap n) ∧
    Function.Exact ((schemePull s i u).weightMap n) ((relativeDelta s i u h).weightMap n) ∧
    Function.Exact ((relativeDelta s i u h).weightMap n)
      ((relativeProjection s j u).weightMap n) :=
  relative_weight_exact s i u h n

/-- Compactly supported cohomology of a quasi-projective scheme, including
singular schemes. The compactification can be changed by `compactSupportIso`. -/
def schemeCompactSupport (X : SchFT K) [IsQuasiProjective X.π] : MHSCat.{0} :=
  letI := Compactification.exists_of_quasiProjective X
  compactSupport s i X

/-- The simplicial MHS uses a cutoff strictly above the degree. -/
abbrev simplicialSchemeMHS (A : SimplicialObject (SchFT K)) :
    MHS (HB (Sp.pt s) ℚ A i) := simplicialMHS s i A

abbrev simplicialCohomology : (SimplicialObject (SchFT K))ᵒᵖ ⥤ MHSCat.{0} :=
  simplicialFunctor s i

theorem simplicialScheme_weights (A : SimplicialObject (SchFT K)) :
    (simplicialSchemeMHS s i A).W (-1) = ⊥ ∧ (simplicialSchemeMHS s i A).W (2 * i) = ⊤ :=
  simplicial_weight_bounds s i A

/-- Ordinary cohomology can be recovered from any smooth surjection. -/
def smoothDescent (p : Arrow (SchFT K)) [Surjective p.hom.hom] [Smooth p.hom.hom] :
    MHSCat.of (schemeMHS s i p.right) ≅ MHSCat.of (simplicialSchemeMHS s i p.cechNerve) :=
  smoothCechIso s i p

/-- Étale version for atlas calculations. -/
def etaleDescent (p : Arrow (SchFT K)) [Surjective p.hom.hom] [Etale p.hom.hom] :
    MHSCat.of (schemeMHS s i p.right) ≅ MHSCat.of (simplicialSchemeMHS s i p.cechNerve) :=
  etaleCechIso s i p

end StackMHS.Betti
