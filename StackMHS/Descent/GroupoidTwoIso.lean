module

public import StackMHS.Descent.GroupoidConjugate

/-!
# Internal natural isomorphisms

For two morphisms of groupoid schemes, a 2-isomorphism is an arrow over
objects satisfying the naturality square on the arrow scheme. All arrows
in the evaluation categories are invertible.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.Groupoids.GroupoidScheme (EvaluationHom)

universe u

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G H K : GroupoidScheme S}

/-- The naturality square of a transformation of internal functors,
written on the universal arrow of G. -/
structure TwoIso (f g : GroupoidScheme.Hom G H) where
  arrow : G.objects ⟶ H.arrows
  source : arrow ≫ H.source = f.mapObjects
  target : arrow ≫ H.target = g.mapObjects
  naturality :
    H.compose (G.target ≫ arrow) f.mapArrows (by
      rw [Category.assoc, source, f.map_target]) =
    H.compose g.mapArrows (G.source ≫ arrow) (by
      rw [Category.assoc, target, g.map_source])

variable {f g h : GroupoidScheme.Hom G H}

/-- Identity transformation. -/
def TwoIso.refl (f : GroupoidScheme.Hom G H) : TwoIso f f where
  arrow := f.mapObjects ≫ H.identity
  source := by rw [Category.assoc, H.source_identity, Category.comp_id]
  target := by rw [Category.assoc, H.target_identity, Category.comp_id]
  naturality := by
    have l := H.left_identity G.arrows f.mapArrows (by
      rw [Category.assoc, Category.assoc, H.source_identity, Category.comp_id])
    have r := H.right_identity G.arrows f.mapArrows (by
      rw [Category.assoc, Category.assoc, H.target_identity, Category.comp_id])
    refine Eq.trans (groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ rfl |>.trans l) ?_
    · rw [← Category.assoc, ← f.map_target, Category.assoc]
    · refine r.symm.trans (groupoidCompose_arrow_eq _ _ _ _ _ _ rfl ?_)
      rw [← Category.assoc, f.map_source, Category.assoc]

/-- The target functor of a natural isomorphism is forced by the
source functor and the arrow on objects. -/
theorem TwoIso.target_ext (α : TwoIso f g) (β : TwoIso f h) (he : α.arrow = β.arrow) :
    g = h := by
  have ho : g.mapObjects = h.mapObjects := by rw [← α.target, ← β.target, he]
  apply CartesianOver.groupoidHom_ext _ _ ho
  let x : H.Evaluation G.arrows := G.source ≫ f.mapObjects
  let y : H.Evaluation G.arrows := G.source ≫ g.mapObjects
  let z : H.Evaluation G.arrows := G.target ≫ g.mapObjects
  let a : x ⟶ y := ⟨G.source ≫ α.arrow, by rw [Category.assoc, α.source],
    by rw [Category.assoc, α.target]⟩
  let b : y ⟶ z := ⟨g.mapArrows, g.map_source, g.map_target⟩
  let c : y ⟶ z := ⟨h.mapArrows, by rw [h.map_source, ← ho], by rw [h.map_target, ← ho]⟩
  have e : a ≫ b = a ≫ c := by
    apply EvaluationHom.ext
    rw [comp_arrow, comp_arrow]
    refine α.naturality.symm.trans ?_
    refine (groupoidCompose_arrow_eq _ _ _ _ _ _ (congrArg (G.target ≫ ·) he) rfl |>.trans
      β.naturality).trans ?_
    exact groupoidCompose_arrow_eq _ _ _ _ _ _ rfl (congrArg (G.source ≫ ·) he.symm)
  exact congrArg (fun p => p.arrow) ((cancel_epi a).mp e)

/-- The conjugating arrow is a natural isomorphism. -/
def conjugateTwoIso (f : GroupoidScheme.Hom G H) (a : G.objects ⟶ H.arrows)
    (hs : a ≫ H.source = f.mapObjects) : TwoIso f (conjugate f a hs) where
  arrow := a
  source := hs
  target := rfl
  naturality := by
    have h := congrArg (fun p => p.arrow)
      ((transportIso f a hs G.arrows).hom.naturality (universal G))
    rw [comp_arrow, comp_arrow] at h
    refine Eq.trans (Eq.trans ?_ h) ?_
    · apply groupoidCompose_arrow_eq _ _ _ _ _ _ rfl
      exact (Category.id_comp f.mapArrows).symm
    · exact groupoidCompose_arrow_eq _ _ _ _ _ _ rfl rfl

theorem TwoIso.eq_conjugate (α : TwoIso f g) : g = conjugate f α.arrow α.source :=
  α.target_ext (conjugateTwoIso f α.arrow α.source) rfl

/-- Precompose a natural isomorphism with an internal functor. -/
def TwoIso.precomp (α : TwoIso f g) (b : GroupoidScheme.Hom K G) :
    TwoIso (AlgebraicGeometry.GroupoidScheme.Hom.comp b f)
      (AlgebraicGeometry.GroupoidScheme.Hom.comp b g) where
  arrow := b.mapObjects ≫ α.arrow
  source := by rw [Category.assoc, α.source]; rfl
  target := by rw [Category.assoc, α.target]; rfl
  naturality := by
    have h := congrArg (b.mapArrows ≫ ·) α.naturality
    rw [groupoidCompose_pre, groupoidCompose_pre] at h
    refine Eq.trans (Eq.trans ?_ h) ?_
    · refine groupoidCompose_arrow_eq _ _ _ _ _ _ ?_ rfl
      rw [← Category.assoc, ← b.map_target, Category.assoc]
    · apply groupoidCompose_arrow_eq _ _ _ _ _ _ rfl
      rw [← Category.assoc, b.map_source, Category.assoc]

/-- Evaluation of a 2-isomorphism on a test scheme. -/
def TwoIso.evaluation (α : TwoIso f g) (T : Over S) : f.evaluation T ≅ g.evaluation T :=
  transportIso f α.arrow α.source T ≪≫
    eqToIso ((conjugate_evaluation f α.arrow α.source T).symm.trans
      (congrArg (fun q => q.evaluation T) α.eq_conjugate.symm))

/-- A factorization of the source through the source of another
2-isomorphism also factors the target if the arrows agree. -/
theorem TwoIso.precomp_target {b c : GroupoidScheme.Hom K H}
    (α : TwoIso f g) (k : GroupoidScheme.Hom K G) (β : TwoIso b c)
    (ho : k.mapObjects ≫ f.mapObjects = b.mapObjects)
    (ha : k.mapArrows ≫ f.mapArrows = b.mapArrows)
    (he : k.mapObjects ≫ α.arrow = β.arrow) :
    AlgebraicGeometry.GroupoidScheme.Hom.comp k g = c := by
  have eq : AlgebraicGeometry.GroupoidScheme.Hom.comp k f = b :=
    CartesianOver.groupoidHom_ext _ _ ho ha
  subst b
  exact (α.precomp k).target_ext β he

end StackMHS.Descent.Groupoid
