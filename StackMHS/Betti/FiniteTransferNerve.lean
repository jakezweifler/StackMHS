module

public import StackMHS.Betti.FiniteTransferFaces
public import StackMHS.Betti.FiniteTransferRow
public import StackMHS.Geometry.GroupoidLevels
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Contracting the cohomology rows of the Stacks scheme nerve

The only extra hypothesis is that the source morphism is proper étale.
In particular the object scheme can be singular or nonproper.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open Stacks.Groupoids.GroupoidScheme
open scoped Simplicial

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

theorem face_square {n : ℕ} (i : Fin (n+2)) :
    IsPullback ((nerve G).δ i.succ) ((nerve G).δ 0) ((nerve G).δ 0) ((nerve G).δ i) := by
  let X := groupoidSimplicialScheme G
  have (T : Over S) : IsGroupoid (G.Evaluation T)ᵒᵖ :=
    ⟨fun {_ _} f => (isIso_unop_iff f).mp inferInstance⟩
  have h := Segal.faces_isPullback X.simplicialScheme (fun T => (G.Evaluation T)ᵒᵖ)
    X.pointEquiv X.pointEquiv_map i
  exact SFT.isPullback_of_hom (h.map (Over.forget S))

theorem first_face_property (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    (hi : ∀ {V W : Scheme.{0}} (f : V ⟶ W) [IsIso f], P f)
    (hs : P (source G).hom) (n : ℕ) : P ((nerve G).δ (0 : Fin (n+2))).hom := by
  have h : P ((nerve G).map Segal.last.op).hom := by
    rw [last_eq_source, SFT.comp_hom, SFT.comp_hom]
    exact P.comp_mem _ _ (hi _) (P.comp_mem _ _ hs (hi _))
  exact P.of_isPullback (SFT.isPullback_hom (segal G n)) h

variable [IsProper (source G).hom] [Etale (source G).hom]

/-- The face squares of a nerve with proper étale source meet all
hypotheses of the row contraction. -/
theorem cartesian_nerve : Betti.FiniteTransfer.Cartesian (nerve G) where
  proper := first_face_property G (@IsProper) (by intros; infer_instance) inferInstance
  etale := by
    have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
      ⟨fun f g _ _ => Etale.etale_comp f g⟩
    exact first_face_property G (@Etale) (by intros; infer_instance) inferInstance
  cartesian := face_square G

end StackMHS.Descent.Groupoid
