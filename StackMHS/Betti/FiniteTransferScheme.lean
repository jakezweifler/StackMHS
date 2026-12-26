module

public import StackMHS.Betti.FiniteTransfer
public import StackMHS.Betti.An.Proper
public import StackMHS.Descent.Scheme
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Transfer along proper étale morphisms

On an analytic fiber a proper étale morphism is a finite covering.
Specialize the normalized transfer and its base change identity to
separated schemes of finite type. All transfers here are rational maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {S : AlgebraicGeometry.Scheme.{0}} (s : S.pt ℂ) {A B E X : SFT S}
    (p : E ⟶ X) [IsProper p.hom] [Etale p.hom]

/-- Proper étale maps are finite covering maps on analytic fibers. -/
theorem cover : FiniteCover (p.an s) :=
  FiniteCover.of_proper (p.hom.isProperMap_an (s := s) p.over)
    (p.hom.isLocalHomeomorph_an (s := s) p.over)

/-- Transfer of cochains from E to X. -/
abbrev transfer : cochain ℚ (E.pt s) ⟶ₖ cochain ℚ (X.pt s) :=
  (cover s p).transfer

/-- Transfer of cohomology classes from E to X. -/
abbrev transferH (i : ℤ) : cohom ℚ (E.pt s) i →ₗ[ℚ] cohom ℚ (X.pt s) i :=
  (cover s p).transferH i

theorem transfer_pull [Surjective p.hom] :
    (transfer s p).comp (pull ℚ (p.an s)) = Cx.Hom.id _ :=
  (cover s p).transfer_pull (Descent.SchemeDescent.an_surjective s p)

@[simp] theorem transferH_pullH [Surjective p.hom] {i : ℤ} (x : cohom ℚ (X.pt s) i) :
    transferH s p i (pullH ℚ (p.an s) i x) = x :=
  (cover s p).transferH_pullH (Descent.SchemeDescent.an_surjective s p) x

theorem pullH_injective [Surjective p.hom] (i : ℤ) :
    Function.Injective (pullH ℚ (p.an s) i) :=
  (cover s p).pullH_injective (Descent.SchemeDescent.an_surjective s p) i

section

variable {p} {q : A ⟶ B} [IsProper q.hom] [Etale q.hom]
    {f : A ⟶ E} {g : B ⟶ X} (sq : IsPullback f q p g)

include sq

omit [IsProper p.hom] [Etale p.hom] [IsProper q.hom] [Etale q.hom] in
theorem cart (b : B.pt s) (e : E.pt s) (h : p.an s e = g.an s b) :
    ∃! a : A.pt s, f.an s a = e ∧ q.an s a = b := by
  have t := (sq.map (SFT.anFunctor s)).map (forget TopCat)
  obtain ⟨a, hf, hq⟩ := Types.exists_of_isPullback t e b h
  refine ⟨a, ⟨hf, hq⟩, fun a' ha => ?_⟩
  exact Types.ext_of_isPullback t (ha.1.trans hf.symm) (ha.2.trans hq.symm)

theorem transfer_baseChange :
    (transfer s q).comp (pull ℚ (f.an s)) = (pull ℚ (g.an s)).comp (transfer s p) :=
  (cover s p).transfer_baseChange (f.an s) (g.an s) (SFT.an_comm s sq.w)
    (cart s sq) (cover s q)

theorem transferH_baseChange {i : ℤ} (x : cohom ℚ (E.pt s) i) :
    transferH s q i (pullH ℚ (f.an s) i x) = pullH ℚ (g.an s) i (transferH s p i x) :=
  (cover s p).transferH_baseChange (f.an s) (g.an s) (SFT.an_comm s sq.w)
    (cart s sq) (cover s q) x

end

end StackMHS.Betti.FiniteTransfer
