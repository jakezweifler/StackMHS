module

public import StackMHS.Duality.GermRelativeDiagram
import StackMHS.Betti.An.SFT

/-!
# Total vanishing cochains and the relative fiber

The inclusion in the fiber of restriction to the closed part is a
quasi-isomorphism on every simplicial level. Totalizing this comparison
gives the relative fiber of the total pullback. The sign in the second
coordinate is handled by Cell.cohFiberIso.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Relative

section Project

universe u v u' v' w

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (P : Cᵒᵖ ⥤ Cx.{w}) (F : D ⥤ C) (Y : SimplicialObject D)

theorem act_boundary (i j : ℕ) :
    ZArrow.act P (boundary (Y ⋙ F) i j) = ZArrow.act (F.op ⋙ P) (boundary Y i j) := by
  by_cases e : i = j + 1
  · subst i
    simp only [boundary_succ, map_sum, map_zsmul, ZArrow.act_of]
    rfl
  · rw [boundary_zero _ _ _ e, boundary_zero _ _ _ e, map_zero, map_zero]

/-- Pull the coefficients back before totalizing or project the simplicial
diagram first. The comparison does not change any entry. -/
def project (n : ℕ) : (obj n Y).coh (F.op ⋙ P) ⟶ₖ (obj n (Y ⋙ F)).coh P where
  f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
  comm := by
    intro a b h z
    ext i q
    change (((obj n (Y ⋙ F)).coh P).d h
      (⟨z.val, z.supp⟩ : ((obj n (Y ⋙ F)).coh P).E a)).val i q =
        (((obj n Y).coh (F.op ⋙ P)).d h z).val i q
    rw [Cell.val_d, Cell.val_d]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (fun u => u.f q (z.val j q)) (act_boundary P F Y i.val j.val)

theorem project_qiso (n : ℕ) : (project P F Y n).Qiso :=
  Cx.Hom.qiso_of_bijective _ fun _ => Function.bijective_iff_has_inverse.mpr
    ⟨fun x => ⟨x.val, x.supp⟩,fun _ => rfl,fun _ => rfl⟩

end Project

variable {S : Scheme.{0}} (s : S.pt ℂ)

abbrev ordinary := GermSum.diagram (SFT.anFunctor s)

def restriction : Cx.NatX (Arrow.rightFunc.op ⋙ ordinary s) (Arrow.leftFunc.op ⋙ ordinary s) where
  app A := pull (A.unop.hom.an s)
  naturality {A B} f := by
    change (pull (f.unop.left.an s)).comp (pull (A.unop.hom.an s)) =
      (pull (B.unop.hom.an s)).comp (pull (f.unop.right.an s))
    rw [← pull_comp, ← pull_comp, SFT.an_comm s f.unop.w]

def inclusion : Cx.NatX (diagram s) (restriction s).fiberPs where
  app A := toRelative (A.unop.hom.an s)
  naturality f := by
    refine Cx.Hom.ext fun i x => Cx.fiber.ext rfl ?_
    exact map_zero ((pull (f.unop.left.an s)).f (i-1))

variable (X : Arrow (SimplicialObject (SFT S))) (n : ℕ)

abbrev ambient := project (ordinary s) Arrow.rightFunc (levels X) n
abbrev closed := project (ordinary s) Arrow.leftFunc (levels X) n
abbrev pullback := Cell.pull (ordinary s) (SimplicialCell.map n X.hom)

theorem comm :
    (pullback s X n).comp (ambient s X n) =
      (closed s X n).comp ((obj n (levels X)).cohNat (restriction s)) := by
  refine Cx.Hom.ext fun a z => Cell.coh_ext fun i q => ?_
  exact val_pull_map (ordinary s) n X.hom ((ambient s X n).f a z) i q

/-- The cochain morphism to the relative fiber of the simplicial diagram. -/
def toTotalFiber :
    (obj n (levels X)).coh (diagram s) ⟶ₖ Cx.fiber (pullback s X n) :=
  (Cx.fiber.map _ _ (comm s X n)).comp
    (((obj n (levels X)).cohFiberIso (restriction s)).hom.comp
      ((obj n (levels X)).cohNat (inclusion s)))

variable [∀ i : ℕ, IsClosedImmersion (X.hom.app (op ⦋i⦌)).hom]

theorem inclusion_qiso (p : ℕ) :
    ((inclusion s).app (op (levels X _⦋p⦌))).Qiso :=
  toRelative_qiso (atLevel s X.hom p) ((X.hom.app (op ⦋p⦌)).isClosedEmbedding_pt s)
    (OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled.regular _ s)
    (OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled.regular _ s)

theorem toTotalFiber_qiso : (toTotalFiber s X n).Qiso :=
  (Cx.fiber.qiso_map (comm s X n) (project_qiso _ _ _ n) (project_qiso _ _ _ n)).comp
    ((Cx.iso_qiso ((obj n (levels X)).cohFiberIso (restriction s))).comp
      ((obj n (levels X)).qiso_cohNat (f := inclusion s) fun i => inclusion_qiso s X i.val))

end StackMHS.Betti.GermSum.Relative
