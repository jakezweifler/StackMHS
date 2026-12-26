module

public import StackMHS.Betti.FiniteTransferRelative
public import StackMHS.Betti.FiniteTransferFrame

/-!
# Relative transfer over a splitting cover

Base change a splitting frame to an arbitrary arrow D → X. Pulling the
relative transfer back to that frame is averaging the relative pullbacks
by its individual sheets. This already holds on the mapping fibers.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {A D E X : SFT S}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}
    (sq : IsPullback v q p u) (T : Frame s p)

/-- Pullback of one sheet to the domain D of the arrow u. -/
def sheet (j : Fin T.size) : pullback T.g u ⟶ A :=
  sq.lift (pullback.fst _ _ ≫ T.u j) (pullback.snd _ _)
    (by rw [Category.assoc, T.over, pullback.condition])

@[reassoc] theorem sheet_fst (j : Fin T.size) :
    sheet s sq T j ≫ v = pullback.fst T.g u ≫ T.u j := sq.lift_fst ..

@[reassoc] theorem sheet_snd (j : Fin T.size) :
    sheet s sq T j ≫ q = pullback.snd T.g u := sq.lift_snd ..

/-- The same index set enumerates the fibers after base change. -/
def frameOver : Frame s q where
  base := pullback T.g u
  g := pullback.snd _ _
  proper := proper_of_cart (IsPullback.of_hasPullback T.g u)
  etale := etale_of_cart (IsPullback.of_hasPullback T.g u)
  size := T.size
  u := sheet s sq T
  over := sheet_snd s sq T
  enumerates := by
    intro b a ha
    have he : p.pt (v.pt a) = T.g.pt ((pullback.fst T.g u).pt b) := by
      rw [← SFT.pt_comp, sq.w, SFT.pt_comp, ha, ← SFT.pt_comp, ← pullback.condition, SFT.pt_comp]
    obtain ⟨j, hj, hu⟩ := T.enumerates _ _ he
    have hf (k : Fin T.size) : v.pt ((sheet s sq T k).pt b) =
        (T.u k).pt ((pullback.fst T.g u).pt b) := by rw [← SFT.pt_comp, sheet_fst, SFT.pt_comp]
    refine ⟨j, ?_, fun k h => hu k ((hf k).symm.trans (congrArg v.pt h))⟩
    have hq : q.pt ((sheet s sq T j).pt b) = q.pt a := by rw [← SFT.pt_comp, sheet_snd, ha]
    have hc : p.pt (v.pt a) = u.pt (q.pt a) := by rw [← SFT.pt_comp, sq.w, SFT.pt_comp]
    exact (cart s sq (q.pt a) (v.pt a) hc).unique ⟨(hf j).trans hj,hq⟩ ⟨rfl,rfl⟩

variable [IsProper p.hom] [Etale p.hom]

theorem split_apply (i : ℤ) (x : (cochain ℚ (E.pt s)).E i) :
    (pull ℚ (T.g.an s)).f i ((transfer s p).f i x) =
      (Fintype.card (Fin T.size) : ℚ)⁻¹ • ∑ j, (pull ℚ ((T.u j).an s)).f i x := by
  have h := (cover s p).transfer_split (T.g.an s) (fun j => (T.u j).an s)
    (fun j => by rw [← SFT.comp_an, T.over]) T.enumerates
  have e := congrArg (fun f => f.f i x) h
  rw [Cx.Hom.smul_f, Cx.Hom.sum_f, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply] at e
  exact e

theorem relative_split :
    (pullPair s (pullback.condition (f := T.g) (g := u))).comp (relative s sq) =
      (Fintype.card (Fin T.size) : ℚ)⁻¹ • ∑ j, pullPair s (sheet_fst s sq T j).symm := by
  have := proper_of_cart sq
  have := etale_of_cart sq
  refine Cx.Hom.ext fun i x => ?_
  rw [Cx.Hom.smul_f, Cx.Hom.sum_f, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply]
  apply Cx.fiber.ext
  · rw [Cx.fiber.fst_smul, map_sum]
    exact split_apply s T i (Cx.fiber.fst x)
  · rw [Cx.fiber.snd_smul, map_sum]
    exact split_apply s (frameOver s sq T) (i-1) (Cx.fiber.snd x)

theorem relativeH_split {i : ℤ} (x : relCohom ℚ (v.an s) i) :
    pullPairH s (pullback.condition (f := T.g) (g := u)) i (relativeH s sq i x) =
      (Fintype.card (Fin T.size) : ℚ)⁻¹ • ∑ j, pullPairH s (sheet_fst s sq T j).symm i x := by
  change ((pullPair s (pullback.condition (f := T.g) (g := u))).H i).comp
    ((relative s sq).H i) x = _
  rw [← Cx.Hom.comp_H, relative_split, Cx.Hom.smul_H, Cx.Hom.sum_H,
    AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply]
  rfl

end StackMHS.Betti.FiniteTransfer
