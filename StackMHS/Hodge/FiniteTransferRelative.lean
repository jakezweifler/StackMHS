module

public import StackMHS.Betti.FiniteTransferRelativeFrame
public import StackMHS.Betti.FiniteTransferRelativeJoint
public import StackMHS.Hodge.FiniteTransfer
public import StackMHS.Hodge.Relative

/-!
# Relative transfer in mixed Hodge structures

Over a proper étale map p the pullback of a pair has a normalized
transfer. There is no smoothness, properness or immersion hypothesis
on either member of the pair. The same finite family of splitting
covers as for ordinary cohomology detects the relative transfer.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {K : Type} [Field K] (s : K →+* ℂ) {A D E X : SchFT K}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}
    [IsProper p.hom] [Etale p.hom] (sq : IsPullback v q p u) (i : ℤ)

/-- Average of relative pullbacks by the sheets of a frame. -/
def relativeFramePull (T : Frame (Sp.pt s) p) :
    MHS.Hom (relativeMHS s i v) (relativeMHS s i (pullback.fst T.g u)) :=
  (Fintype.card (Fin T.size) : ℚ)⁻¹ •
    ∑ j, relativePull s i _ _ _ _ (sheet_fst (Sp.pt s) sq T j)

theorem relativeFramePull_apply (T : Frame (Sp.pt s) p)
    (x : relCohom ℚ (v.an (Sp.pt s)) i) :
    (relativePull s i (pullback.fst T.g u) u T.g (pullback.snd T.g u) pullback.condition.symm).toLinearMap
        (relativeH (Sp.pt s) sq i x) =
      (relativeFramePull s sq i T).toLinearMap x := by
  change _ = MHS.Hom.toLinearMapₗ (relativeFramePull s sq i T) x
  rw [relativeFramePull, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  exact relativeH_split (Sp.pt s) sq T x

/-- Relative transfer on singular cohomology, with its mixed Hodge structure. -/
def relativeMorphism : MHS.Hom (relativeMHS s i v) (relativeMHS s i u) := by
  let T := frame (Sp.pt s) p
  refine MHS.Hom.ofJoint
    (Y := fun j => MHSCat.of (relativeMHS s i (pullback.fst (T j).g u)))
    (relativeH (Sp.pt s) sq i)
    (fun j => relativePull s i _ u (T j).g (pullback.snd (T j).g u) pullback.condition.symm)
    (fun j => relativeFramePull s sq i (T j))
    (fun j => relativeFramePull_apply s sq i (T j)) ?_
  exact relative_joint (Sp.pt s)
    (p := fun j => (T j).g)
    (q := fun j => pullback.snd (T j).g u)
    (v := fun j => pullback.fst (T j).g u)
    (fun j => IsPullback.of_hasPullback (T j).g u) (frame_covers (Sp.pt s) p)

@[simp] theorem relativeMorphism_linear :
    (relativeMorphism s sq i).toLinearMap = relativeH (Sp.pt s) sq i := rfl

@[simp] theorem relativeMorphism_pull [Surjective p.hom] :
    (relativeMorphism s sq i).comp (relativePull s i v u p q sq.w.symm) = MHS.Hom.id _ :=
  MHS.Hom.ext (LinearMap.ext (pullH_split (Sp.pt s) sq))

theorem relativeMorphism_projection :
    (relativeProjection s i u).comp (relativeMorphism s sq i) =
      (morphism s p i).comp (relativeProjection s i v) :=
  MHS.Hom.ext (LinearMap.ext (relativeH_projection (Sp.pt s) sq))

theorem relativeMorphism_delta [IsProper q.hom] [Etale q.hom] {j : ℤ} (h : i+1=j) :
    (relativeMorphism s sq j).comp (relativeDelta s i v h) =
      (relativeDelta s i u h).comp (morphism s q i) :=
  MHS.Hom.ext (LinearMap.ext (relativeH_delta (Sp.pt s) sq h))

section BaseChange

variable {A' D' E' X' : SchFT K} {u' : D' ⟶ X'} {v' : A' ⟶ E'}
    {p' : E' ⟶ X'} {q' : A' ⟶ D'} [IsProper p'.hom] [Etale p'.hom]
    (sq' : IsPullback v' q' p' u') {a : A' ⟶ A} {d : D' ⟶ D} {e : E' ⟶ E} {x : X' ⟶ X}
    (left : a ≫ v = v' ≫ e) (right : d ≫ u = u' ≫ x)
    (outer : IsPullback e p' p x) (inner : IsPullback a q' q d)

include outer inner

/-- Base change of the relative transfer on the actual mapping fibers. -/
theorem relative_baseChange :
    (relative (Sp.pt s) sq').comp (pullPair (Sp.pt s) left.symm) =
      (pullPair (Sp.pt s) right.symm).comp (relative (Sp.pt s) sq) := by
  have := proper_of_cart sq
  have := etale_of_cart sq
  have := proper_of_cart sq'
  have := etale_of_cart sq'
  refine Cx.Hom.ext fun j y => Cx.fiber.ext ?_ ?_
  · exact congrArg (fun f => f.f j (Cx.fiber.fst y)) (transfer_baseChange (Sp.pt s) outer)
  · exact congrArg (fun f => f.f (j-1) (Cx.fiber.snd y)) (transfer_baseChange (Sp.pt s) inner)

/-- Cartesian changes of pairs commute with transfer in MHSCat. -/
theorem relativeMorphism_baseChange :
    (relativeMorphism s sq' i).comp (relativePull s i v' v e a left) =
      (relativePull s i u' u x d right).comp (relativeMorphism s sq i) := by
  refine MHS.Hom.ext (LinearMap.ext fun y => ?_)
  change ((relative (Sp.pt s) sq').H i).comp ((pullPair (Sp.pt s) left.symm).H i) y =
    ((pullPair (Sp.pt s) right.symm).H i).comp ((relative (Sp.pt s) sq).H i) y
  rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H, relative_baseChange s sq sq' left right outer inner]

end BaseChange

end StackMHS.Betti.FiniteTransfer
