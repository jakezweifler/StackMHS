module

public import StackMHS.Duality.GermRelativeComparison
public import StackMHS.Duality.GermOpen
public import StackMHS.Duality.GermSupported

/-!
# Naturality of the inclusion of invariant cochains

Pullback in simplicial degree zero preserves invariance for any simplicial
map. For a map of pairs, pullback on the ambient diagram preserves
vanishing along the closed diagram. Both inclusions in total cochains
commute with these pullbacks, without assumptions on the diagrams.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality

section Abstract

universe u v w

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w})
    (X Y : SimplicialObject.Augmented C) (f : X.left ⟶ Y.left)

theorem face_map (j : Fin 2) :
    (P.map (X.left.δ j).op).comp (P.map (f.app (op ⦋0⦌)).op) =
      (P.map (f.app (op ⦋1⦌)).op).comp (P.map (Y.left.δ j).op) := by
  change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun u => P.map u.op) (f.naturality (SimplexCategory.δ j).op)

def pullRows : (invariantRows P Y).cx ⟶ₖ (invariantRows P X).cx :=
  (P.map (f.app (op ⦋0⦌)).op).restrict (by
    intro i z hz
    rw [mem_invariantRows] at hz ⊢
    exact (congrArg (fun a => a.f i z) (face_map P X Y f 0)).trans
      ((congrArg ((P.map (f.app (op ⦋1⦌)).op).f i) hz).trans
        (congrArg (fun a => a.f i z) (face_map P X Y f 1)).symm))

theorem pull_fromInvariant (n : ℕ) :
    (Cell.pull P (SimplicialCell.map n f)).comp (fromInvariant P Y n) =
      (fromInvariant P X n).comp (pullRows P X Y f) := by
  refine Cx.Hom.ext fun i z => ?_
  rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  refine eq_of_supported_zero P X ?_ (supported_fromInvariant _ _ _) ?_
  · intro j q hj
    rw [val_pull_map, supported_fromInvariant P Y z j q hj, map_zero]
  · rw [val_pull_map, val_fromInvariant, val_fromInvariant]
    rfl

end Abstract

variable {S : Scheme.{0}} (s : S.pt ℂ)
    {X Y : SimplicialObject (SFT S)} (f : X ⟶ Y) {i : ℤ}

abbrev invPull : invariant s Y ⟶ₖ invariant s X :=
  pullRows (diagram (SFT.anFunctor s)) (augment X) (augment Y) f

theorem val_invPull (c : (invariant s Y).E i) :
    (rows s X).val ((invPull s f).f i c) = (pull (atLevel s f 0)).f i ((rows s Y).val c) := rfl

variable {P Q : Arrow (SimplicialObject (SFT S))} (u : P ⟶ Q)

def levelMap : Relative.levels P ⟶ Relative.levels Q where
  app j := Arrow.homMk' (u.left.app j) (u.right.app j)
    (congrArg (fun a => a.app j) u.w)
  naturality _ _ g := Arrow.hom_ext _ _ (u.left.naturality g) (u.right.naturality g)

abbrev relPull : Relative.invariant s Q ⟶ₖ Relative.invariant s P :=
  pullRows (Relative.diagram s) (Relative.augment P) (Relative.augment Q) (levelMap u)

abbrev relVal (P : Arrow (SimplicialObject (SFT S))) :
    Relative.invariant s P ⟶ₖ cochains (level s P.right 0) :=
  (relativeVertex s P).ι.comp (relativeRows s P).ι

theorem val_relPull (c : (Relative.invariant s Q).E i) :
    (relVal s P).f i ((relPull s u).f i c) =
      (pull (atLevel s u.right 0)).f i ((relVal s Q).f i c) := rfl

theorem square (n : ℕ) :
    SimplicialCell.map n u.left ≫ SimplicialCell.map n Q.hom =
      SimplicialCell.map n P.hom ≫ SimplicialCell.map n u.right := by
  rw [← map_comp, ← map_comp, u.w]

abbrev fiberPull (n : ℕ) :
    Cx.fiber (Relative.pullback s Q n) ⟶ₖ Cx.fiber (Relative.pullback s P n) :=
  Cx.fiber.map _ _ (Cell.pull_square _ _ _ _ _ (square u n))

theorem comparison_natural (n : ℕ) :
    (fiberPull s u n).comp (Relative.comparison s Q n) =
      (Relative.comparison s P n).comp (relPull s u) := by
  refine Cx.Hom.ext fun a z => Cx.fiber.ext ?_ ?_
  · refine Cell.coh_ext fun j q => ?_
    rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      fiberPull, Cx.fiber.fst_map, val_pull_map, Relative.comparison_fst,
      Relative.comparison_fst]
    have h := congrArg (fun g => g.f a z)
      (pull_fromInvariant (Relative.diagram s) (Relative.augment P) (Relative.augment Q)
        (levelMap u) n)
    rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
    rw [relPull, ← h, val_pull_map]
    rfl
  · rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      fiberPull, Cx.fiber.snd_map, Relative.comparison_snd, Relative.comparison_snd, map_zero]

end StackMHS.Betti.GermSum.Naturality
