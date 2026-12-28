import StackMHS.Geometry.EtaleAtlas
import StackMHS.Geometry.GroupoidLevels

/-! Étale models of actual Deligne–Mumford stacks, including all nerve levels. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

#check @DMStack.exists_affineEtaleModel
#check @DMStack.exists_etaleModel

#print axioms AtlasShrink.etale
#print axioms AtlasShrink.exists_etale_cover
#print axioms EtaleAtlas.chart_smooth
#print axioms EtaleAtlas.exists_affine
#print axioms Descent.StackPresentation.source_etale
#print axioms Descent.AtlasRelation.exists_affine_sft
#print axioms Descent.AtlasRelation.source_etale
#print axioms DMStack.exists_affineEtaleModel
#print axioms DMStack.exists_etaleModel

variable {B : BigFppfSite.{0}} {h : B.Contains (Sp ℂ)}
    (X : DMStack.{w} B (Sp ℂ) h)
    (hsm : AlgebraicStacks.IsSmooth B (Sp ℂ) h (structureMorphism B (Sp ℂ) h X.obj.algebraicStack))

include hsm in
example : ∃ D : SchemeModel X.obj.stack,
    Etale (source D.schemes.derealization).hom ∧
    ∀ n : ℕ, Smooth ((nerve D.schemes.derealization) _⦋n⦌).π ∧
      IsQuasiProjective ((nerve D.schemes.derealization) _⦋n⦌).π := by
  obtain ⟨D, hu, hqu, hqr, he⟩ := DMStack.exists_etaleModel X hsm
  exact ⟨D, he, fun n => ⟨level_smooth _ n, level_quasiProjective _ n⟩⟩
