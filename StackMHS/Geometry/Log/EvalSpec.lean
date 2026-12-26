/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Log/EvalSpec.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance linter to allow conditional proof steps.
-/
module

public import StackMHS.Geometry.Log.Eval
public import StackMHS.Geometry.Log.CohSpec
public import StackMHS.Hodge.Cx.RBC
public import StackMHS.Geometry.QC.HFinite

/-!
# Finiteness and derived base change, including form-degree cutoff

`LogFam.EvalFacts` assembly node.

The finiteness hypothesis on forms, `Admissible`, holds for ordinary
families as well as for families with logarithmic 1-forms a vector bundle.
For base change we require either the extension of scalars to be flat,
or the scheme and terms flat over the base (for instance via
`FlatFamily`).
-/

-- Conditional interfaces receive their instances in separate assembly proofs.
set_option linter.concreteInstances false

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace DiffSpace

/-- The derived de Rham theory, possibly cut below some form degree. -/
inductive IsDR : Theory → Prop where
  | all : IsDR derived
  | cut (p : ℤ) : IsDR (derivedF p)

end DiffSpace

namespace LogFam

open DiffSpace

attribute [local irreducible] derived derivedF space Map.space spaceScalar

class EvalFacts : Prop where
  vertex_finite {K : Type} [CommRing K] [IsNoetherianRing K]
    {F : Theory} (hF : IsDR F)
    {S : LogSch} (s : S.X ⟶ Sp K) [IsIso s] {A : LogFam S}
    (proj : IsProjective A.π.hom) (adm : A.Admissible) :
    letI := A.evalAction F s.spSections
    (A.evalObj F).IsHFinite K
  vertex_rbc {K L : Type} [CommRing K] [CommRing L]
    {F : Theory} (hF : IsDR F)
    (σ : K →+* L)
    {S T : LogSch} (t : T.X ⟶ Sp K) [IsIso t] (s : S.X ⟶ Sp L) [IsIso s]
    {u : S ⟶ T} {A : LogFam S} {B : LogFam T} {f : A.Map B u}
    (adm : B.Admissible) (ft : IsSFT B.π.hom) (bc : f.IsBC)
    (square : u.hom ≫ t = s ≫ Sp.map σ) (flat : σ.Flat ∨ B.FlatFamily) :
    letI := B.evalAction F t.spSections
    letI := A.evalAction F s.spSections
    (f.eval F).RBC σ

namespace EvalFacts

variable [EvalFacts]
variable {K L : Type} [CommRing K] [CommRing L]
variable {F : Theory}

/-- Ordinary, over an affine base. -/
lemma ofSFT_finite [IsNoetherianRing K] (hF : IsDR F) (X : SchFT K)
    (proj : IsProjective X.π) :
    ((Geo.naive F K).obj (.op X)).IsHFinite K := by
  let : IsIso (𝟙 (Sp K)) := IsIso.id _
  exact vertex_finite (S := .units (Sp K)) (A := (ofSFT _).obj X) hF
    (𝟙 (Sp K)) proj (admissible_ofSFT _ X)

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

lemma ofSFT_rbc (hF : IsDR F) (σ : K →+* L) (X : SchFT K)
    (flat : σ.Flat ∨ ((ofSFT _).obj X).FlatFamily) :
    ((Geo.naiveBase F σ).app (.op X)).RBC σ := by
  let : IsIso (𝟙 (Sp K)) := IsIso.id _
  let : IsIso (𝟙 (Sp L)) := IsIso.id _
  exact vertex_rbc (S := .units (Sp L)) (T := .units (Sp K)) (f := (Geo.naiveCart σ).app X)
    hF σ (𝟙 (Sp K)) (𝟙 (Sp L)) (admissible_ofSFT _ X) (inferInstanceAs (IsSFT X.π))
    ((Geo.naiveCart_isBC σ).app X)
    ((Category.comp_id _).trans (Category.id_comp _).symm) flat

variable {S T : LogSch} {u : S ⟶ T}
variable {J : Type*} [Category* J] {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T}

lemma eval_finite [IsNoetherianRing K] (hF : IsDR F) (s : S.X ⟶ Sp K) [IsIso s]
    (proj : ∀ j, IsProjective (X.obj j).π.hom) (adm : ∀ j, (X.obj j).Admissible) :
    letI := evalScalar F X s.spSections
    ∀ j, ((eval F X).obj j).IsHFinite K :=
  fun j => vertex_finite hF s (proj j.unop) (adm j.unop)

lemma eval_rbc (hF : IsDR F) (σ : K →+* L)
    (t : T.X ⟶ Sp K) [IsIso t] (s : S.X ⟶ Sp L) [IsIso s]
    {f : DMap X Y u} (adm : ∀ j, (Y.obj j).Admissible) (ft : ∀ j, IsSFT (Y.obj j).π.hom)
    (bc : f.IsBC) (square : u.hom ≫ t = s ≫ Sp.map σ)
    (flat : σ.Flat ∨ ∀ j, (Y.obj j).FlatFamily) :
    letI := evalScalar F Y t.spSections
    letI := evalScalar F X s.spSections
    (f.eval F).RBC σ :=
  fun j => vertex_rbc hF σ t s (adm j.unop) (ft j.unop) (bc.app j.unop) square
    (flat.imp_right (fun h => h j.unop))

end EvalFacts
end LogFam
end OAI.NumberTheory.Transcendence
