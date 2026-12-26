module

public import StackMHS.Geometry.QuasiProjectiveCoproduct
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of finite disjoint unions in SFT

Local properties of a morphism out of a finite coproduct can be checked
on each summand. In particular, smoothness of the individual members of
a closed family suffices for smoothness of its covering object over the
base, independently of the intersections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StackMHS.SFTSum

variable {S T : Scheme.{0}} {ι : Type} [Finite ι] (Y : ι → SFT S)

theorem locally_iff (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (f : (∐ Y).X ⟶ T) :
    P f ↔ ∀ i, P ((Sigma.ι Y i).hom ≫ f) := by
  rw [← P.cancel_left_of_respectsIso (underlyingIso Y).hom,
    IsZariskiLocalAtSource.iff_of_openCover (P := P)
      (sigmaOpenCover (fun i => (Y i).X))]
  simp only [inclusion_hom, Category.assoc]
  rfl

theorem smooth [∀ i, Smooth (Y i).π] : Smooth (∐ Y).π := by
  have : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine (locally_iff Y (@Smooth) _).mpr fun i => ?_
  rw [(Sigma.ι Y i).over]
  infer_instance

end StackMHS.SFTSum
