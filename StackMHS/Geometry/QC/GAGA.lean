/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/QC/GAGA.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance linter to allow conditional proof steps.
-/
module

public import StackMHS.Geometry.QC.Comparison
public import StackMHS.Geometry.QC.Disk

/-!
# Analytic-algebraic comparison spec

`QC.GAGA`: goal node covering both the absolute case over a subfield
of ℂ, and the relative case over a disk (in an open of the affine line).
Use any analytic model with correctly embedded underlying space and a
comparison isomorphism on the ring stalks with `ASheaf`.

Output `QC.Comp` bundles comparison for modules (`module`, `sections`)
and complexes (`terms`, `cohom`, `cut`). See `QC.Comparison` file.

Sheaf coefficients here in universe 0.
-/

-- Conditional interfaces receive their instances in separate assembly proofs.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace QC

section
variable {X : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]
variable {T : Site.{0}} {f : Geom T (TopSite X)}
variable {R : RingSh.{0,0} T}

/-- Coherent comparison for a given map from an analytic model. -/
abbrev Comp (π : X ⟶ Sp A) (σ : A →+* B)
    (φ : RingSh.Map f X.𝒪 R) (β : B →+* R.Sections) : Prop :=
  FlatComparison.{0,0} σ φ π.spSections β ModSh.FP

end

class GAGA : Prop where
  absolute {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    [IsProjective π] {s : (Sp k).pt ℂ}
    {Z : Type} [TopologicalSpace Z] {R : RingSh.{0,0} (TopSite Z)} {i : C(Z, π.An s)}
    (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R)
    (he : IsEmbedding i) (hr : Surjective i) (hρ : ∀ z, Bijective (ρ z)) :
    Comp π s.toRingHom (ρ.topComp (π.anUnit s))
      (ρ.sections.comp (π.ASheaf s).holScalar)
  disk {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k} {s : (Sp k).pt ℂ}
    {A : Type} [CommRing A] {f : X ⟶ Sp A} [IsProjective f]
    {g : k →+* A} {t : A} {U : Opens ℂ} {σ : A →+* HolFunc U}
    {Z : Type} [TopologicalSpace Z] {R : RingSh.{0,0} (TopSite Z)} {i : C(Z, π.An s)}
    (hd : IsDiskMap s.toRingHom g t σ)
    (hb : ∃ c r, 0 < r ∧ (U : Set ℂ) = Metric.ball c r)
    (hf : f ≫ Sp.map g = π)
    (ρ : RingSh.Map (TopSite.map i) (π.ASheaf s) R)
    (he : IsEmbedding i)
    (hr : Set.range i = diskOpens π s f t U)
    (hρ : ∀ z, Bijective (ρ z)) :
    Comp f σ (ρ.topComp (π.anUnit s))
      (diskSections (t := t) (f := f) ρ (fun z => Set.ext_iff.mp hr _ |>.mp ⟨z,rfl⟩))

namespace GAGA

lemma canonical [GAGA] {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [IsProjective π] (s : (Sp k).pt ℂ) :
    Comp π s.toRingHom (π.anUnit s) (π.ASheaf s).holScalar :=
  absolute (.topId _) IsEmbedding.id surjective_id (fun _ => bijective_id)

end GAGA
end QC
end OAI.NumberTheory.Transcendence
