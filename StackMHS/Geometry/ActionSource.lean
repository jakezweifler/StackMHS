module

public import StackMHS.Geometry.ActionGroupoid
public import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.FiniteCoproduct
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteCoproduct
public import StacksFrontier.AlgebraicGeometry.Spaces.Representability

/-!
# The finite étale source of a finite action groupoid

The explicit coproduct of copies of the object scheme identifies
the source with the fold map. In particular membership of the objects
in the chosen big fppf site suffices also for the arrows.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StackMHS.ActionNerve

namespace StackMHS.FiniteAction

variable {G : Type} [Group G] [Finite G] {S : Scheme.{0}} {X : SFT S}
    (a : G →* End X)

/-- The coproduct of the object schemes, now in schemes rather than the slice. -/
def arrowSchemeIso : (∐ fun _ : G => X.X) ≅ (groupoid a).arrows.left :=
  SFTSum.underlyingIso (fun _ : G => X) ≪≫ (Over.forget S).mapIso (arrowsIso a)

@[reassoc] theorem ι_arrowSchemeIso (g : G) :
    Sigma.ι (fun _ : G => X.X) g ≫ (arrowSchemeIso a).hom = (leg a g).left := by
  change _ ≫ (SFTSum.underlyingIso (fun _ : G => X)).hom ≫ (arrowsIso a).hom.left = _
  rw [← Category.assoc, ← SFTSum.inclusion_hom]
  exact congrArg Over.Hom.left (incl_cofanMap (leg a) g)

theorem source_fold :
    (show (groupoid a).arrows.left ⟶ X.X from (groupoid a).source.left) =
      (arrowSchemeIso a).inv ≫ Sigma.desc (fun _ : G => 𝟙 X.X) := by
  apply (cancel_epi (arrowSchemeIso a).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro g
  rw [ι_arrowSchemeIso_assoc, Sigma.ι_comp_desc]
  exact congrArg Over.Hom.left (leg_source a g)

scoped instance source_finite : IsFinite (groupoid a).source.left := by
  exact (congrArg (@IsFinite _ X.X) (source_fold a)).mpr (by infer_instance)

scoped instance source_etale : Etale (groupoid a).source.left := by
  have := etale_sigmaDesc (fun _ : G => 𝟙 X.X) (fun _ => by infer_instance)
  exact (congrArg (@Etale _ X.X) (source_fold a)).mpr (by infer_instance)

/-- A single site membership proof is enough for all the scheme data. -/
theorem contains_arrows {B : BigFppfSite.{0}} (hX : B.Contains X.X) :
    B.Contains (groupoid a).arrows.left :=
  B.contains_of_isOpenImmersion (arrowSchemeIso a).inv
    (B.contains_sigma (fun _ : G => X.X) (fun _ => hX))

end StackMHS.FiniteAction
