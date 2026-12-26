module

public import StackMHS.Betti.Point.Limits
public import StackMHS.Geometry.Proj.ProjectiveClopen
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import StackMHS.Geometry.Resolution.Disjoint

/-!
# Projective and quasi-projective finite coproducts of SFT schemes

The forgetful functor identifies a finite coproduct over S with a disjoint
union of schemes. Its summands are clopen. We apply the clopen gluing
theorems for global projective embeddings over an arbitrary base.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Resolution

namespace StackMHS.SFTSum

variable {S T : Scheme.{0}} {ι : Type} [Finite ι] (Y : ι → SFT S)

/-- The comparison on underlying schemes in the direction of the inclusions. -/
abbrev underlyingIso : (∐ fun i => (Y i).X) ≅ (∐ Y).X :=
  (PreservesCoproduct.iso (SFT.forget S) Y).symm

theorem inclusion_hom (i : ι) :
    (Sigma.ι Y i).hom = Sigma.ι (fun j => (Y j).X) i ≫ (underlyingIso Y).hom := by
  change (SFT.forget S).map (Sigma.ι Y i) = _
  rw [underlyingIso, Iso.symm_hom, PreservesCoproduct.iso_inv]
  exact (ι_comp_sigmaComparison (SFT.forget S) Y i).symm

theorem inclusion_open (i : ι) : IsOpenImmersion (Sigma.ι Y i).hom := by
  rw [inclusion_hom]
  infer_instance

theorem inclusion_closed (i : ι) : IsClosedImmersion (Sigma.ι Y i).hom := by
  rw [inclusion_hom]
  have := sigma_closed (X := fun j => (Y j).X) i
  infer_instance

attribute [local instance] inclusion_open inclusion_closed

theorem inclusion_cover (x : (∐ Y).X) : ∃ i, x ∈ Set.range (Sigma.ι Y i).hom := by
  obtain ⟨i, y, hy⟩ := sigma_cover (X := fun j => (Y j).X) ((underlyingIso Y).inv x)
  refine ⟨i, y, ?_⟩
  rw [inclusion_hom, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

theorem isQuasiProjective_iff (f : (∐ Y).X ⟶ T) :
    IsQuasiProjective f ↔ ∀ i, IsQuasiProjective ((Sigma.ι Y i).hom ≫ f) :=
  IsQuasiProjective.iff_clopen_cover f (fun i => (Sigma.ι Y i).hom) (inclusion_cover Y)

theorem isProjective_iff (f : (∐ Y).X ⟶ T) :
    IsProjective f ↔ ∀ i, IsProjective ((Sigma.ι Y i).hom ≫ f) :=
  IsProjective.iff_clopen_cover f (fun i => (Sigma.ι Y i).hom) (inclusion_cover Y)

theorem quasiProjective [∀ i, IsQuasiProjective (Y i).π] : IsQuasiProjective (∐ Y).π := by
  refine (isQuasiProjective_iff Y _).mpr fun i => ?_
  rw [(Sigma.ι Y i).over]
  infer_instance

theorem projective [∀ i, IsProjective (Y i).π] : IsProjective (∐ Y).π := by
  refine (isProjective_iff Y _).mpr fun i => ?_
  rw [(Sigma.ι Y i).over]
  infer_instance

end StackMHS.SFTSum
