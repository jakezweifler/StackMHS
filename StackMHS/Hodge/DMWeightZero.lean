module

public import StackMHS.Geometry.EtaleAtlas
public import StackMHS.Hodge.EtaleGroupoid

/-!
# Weight zero for smooth separated finite-type Deligne–Mumford stacks

Pass from the canonical cohomology functor to a scheme model built from
an affine étale atlas. In positive degrees the full weight-zero subspace
vanishes. No compactification or properness of the stack is required.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.DMStack

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    (s : K →+* ℂ) (X : DMStack.{w} B (Sp K) hS)

/-- The positive cohomology of a smooth separated finite-type DM stack
has strictly positive weights. Here cohomology is the atlas-independent
stable Betti cohomology of the nerve. -/
theorem weightZero_vanishes
    (hsm : AlgebraicStacks.IsSmooth B (Sp K) hS
      (structureMorphism B (Sp K) hS X.obj.algebraicStack))
    (q : ℤ) (hq : 0 < q) : (H s q X).str.W 0 = ⊥ := by
  lift q to ℕ using hq.le
  obtain ⟨D, hu, hqu, hqr, he⟩ := exists_etaleModel X hsm
  exact MHSCat.weight_bot_of_weightMono (inModelIso s q X D).hom
    (GroupoidBetti.weightZero_vanishes s D.schemes.derealization q (by omega))

/-- The complex case needs no auxiliary field embedding. -/
theorem complex_weightZero_vanishes {h : B.Contains (Sp ℂ)}
    (Y : DMStack.{w} B (Sp ℂ) h)
    (hsm : AlgebraicStacks.IsSmooth B (Sp ℂ) h
      (structureMorphism B (Sp ℂ) h Y.obj.algebraicStack))
    (q : ℤ) (hq : 0 < q) : (H (RingHom.id ℂ) q Y).str.W 0 = ⊥ :=
  weightZero_vanishes _ Y hsm q hq

end StackMHS.DMStack
