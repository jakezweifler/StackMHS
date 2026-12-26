module

public import StackMHS.Betti.Triple
public import StackMHS.Hodge.LongExact
public import StackMHS.Hodge.Relative

/-!
# Relative cohomology of a triple in mixed Hodge structures

The singular long exact sequence for D → E → X is a long exact sequence
of rational mixed Hodge structures. In particular it remains exact on
each Wₙ, gr⁽ᵂ⁾ₙ and Fᵖ. No smoothness is required for these maps.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    {D E X : SchFT K}

/-- Bundle the relative group at a chosen degree. -/
def relativeObj (f : D ⟶ X) (i : ℤ) := MHSCat.of (relativeMHS s i f)

/-- The pair sequence as a long exact sequence in MHS. -/
theorem relativeLES (u : D ⟶ X) :
    MHSCat.LongExact (A := relativeObj s u)
      (B := fun i => MHSCat.of (singularMHS s i X))
      (C := fun i => MHSCat.of (singularMHS s i D))
      (fun i => MHSCat.ofHom (relativeProjection s i u))
      (fun i => MHSCat.ofHom (singularPull s i u))
      (fun {i _} h => MHSCat.ofHom (relativeDelta s i u h)) where
  left {i _} h := (relative_exact s i u h).2.2
  mid i := (relative_exact s i u (j := i+1) rfl).1
  right {i _} h := (relative_exact s i u h).2.1

namespace Triple

variable (u : D ⟶ E) (v : E ⟶ X) (t : D ⟶ X) (e : u ≫ v = t)

def first (i : ℤ) : relativeObj s v i ⟶ relativeObj s t i :=
  MHSCat.ofHom (relativePull s i t v (𝟙 X) u (e.trans (Category.comp_id _).symm))

def second (i : ℤ) : relativeObj s t i ⟶ relativeObj s u i :=
  MHSCat.ofHom (relativePull s i u t v (𝟙 D) ((Category.id_comp _).trans e.symm))

def connecting ⦃i j : ℤ⦄ (h : i + 1 = j) :
    relativeObj s u i ⟶ relativeObj s v j :=
  MHSCat.ofHom (relativeProjection s i u) ≫ MHSCat.ofHom (relativeDelta s i v h)

theorem longExact :
    MHSCat.LongExact (first s u v t e) (second s u v t e) (connecting s u v) where
  left {i _} h := exact_delta_left (SFT.anFunctor (Sp.pt s)) ℚ u v t e i h
  mid i := exact_left_right (SFT.anFunctor (Sp.pt s)) ℚ u v t e i
  right {i _} h := exact_right_delta (SFT.anFunctor (Sp.pt s)) ℚ u v t e i h

end Triple

end StackMHS.Betti
