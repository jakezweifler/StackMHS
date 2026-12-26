module

public import StackMHS.Boundary.Scheme
public import StackMHS.Hodge.CellBounds

/-!
# Signed rows of geometric mixed Hodge structures

Apply the rational single-cell realization to an injection diagram of schemes
over a field embedded in ℂ. In every degree q we obtain the alternating
complex in mixed Hodge structures, pure of weight q for smooth projective
levels. Its bottom row recovers the H⁰ calculation by path components.

As in the geometric realization, opposition and comparison of filtrations
are explicit inputs via `Geo.Mixed`.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Boundary.SFTBranches

open Branches

variable {K : Type} [Field K] [Geo.Mixed] (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  (q : ℤ) {n : ℕ}

/-- Geometric mixed Hodge structures in cohomological degree q on the entire
diagram of ordered branches. -/
abbrev geometricRow := X.row (Betti.schemeFunctor s q)

/-- The underlying rational differential uses the actual pullback maps on
the Betti groups of the single cells. -/
theorem geometric_differential (a : (X.geometricRow s q).alternating n) :
    ((X.geometricRow s q).differential n a).val =
      ∑ i : Fin (n + 1), faceSign i • Cell.pullB (Sp.pt s) ℚ q
        (Cell.singleMap (X.pull i.succAboveEmb)) a.val :=
  (X.geometricRow s q).differential_apply a

/-- Smooth projective levels are pure in the chosen degree. -/
theorem geometric_term_pure [Smooth (X.level n).π] [IsProjective (X.level n).π] :
    ((X.geometricRow s q).term n).str.IsPure q :=
  (X.geometricRow s q).term_pure (Betti.smoothProjective_pure s q (X.level n))

/-- At a smooth projective level its cohomology along the row is pure too.
The adjacent levels need no hypotheses. -/
theorem geometric_homology_pure [Smooth (X.level n).π] [IsProjective (X.level n).π] :
    ((X.geometricRow s q).cochains.homology n).str.IsPure q :=
  (X.geometricRow s q).homology_pure (Betti.smoothProjective_pure s q (X.level n))

/-- In degree zero projectivity and smoothness are unnecessary. -/
theorem geometric_zero_pure (n : ℕ) :
    ((X.geometricRow s 0).term n).str.IsPure 0 := by
  apply BranchRow.term_pure
  change (Betti.cellMHS (Cell.single (X.level n)) s 0).IsPure _
  rw [Betti.scheme_zero_eq]
  exact Betti.singleH0_pure _ _

/-- Compare geometric degree zero with the independent H⁰ construction by
the identity on the underlying cohomology groups. -/
def toH0Row : BranchRow.Hom (X.geometricRow s 0) (X.h0Row (Sp.pt s)) where
  app n :=
    { toLinearMap := LinearMap.id
      mapW i := by
        change ((Betti.cellMHS (Cell.single (X.level n)) s 0).W i).map LinearMap.id ≤ _
        rw [Betti.scheme_zero_eq, Submodule.map_id]
        exact le_rfl
      mapF i := by
        change ((Betti.cellMHS (Cell.single (X.level n)) s 0).F i).map
          ((LinearMap.id (R := ℚ)).baseChange ℂ) ≤ _
        rw [Betti.scheme_zero_eq, LinearMap.baseChange_id, Submodule.map_id]
        exact le_rfl }
  naturality _ _ := rfl

/-- The inverse comparison on all terms of the injection diagram. -/
def fromH0Row : BranchRow.Hom (X.h0Row (Sp.pt s)) (X.geometricRow s 0) where
  app n :=
    { toLinearMap := LinearMap.id
      mapW i := by
        change ((Betti.singleH0 (Sp.pt s) (X.level n)).W i).map LinearMap.id ≤
          (Betti.cellMHS (Cell.single (X.level n)) s 0).W i
        rw [Betti.scheme_zero_eq, Submodule.map_id]
      mapF i := by
        change ((Betti.singleH0 (Sp.pt s) (X.level n)).F i).map
          ((LinearMap.id (R := ℚ)).baseChange ℂ) ≤ (Betti.cellMHS (Cell.single (X.level n)) s 0).F i
        rw [Betti.scheme_zero_eq, LinearMap.baseChange_id, Submodule.map_id] }
  naturality _ _ := rfl

/-- The bottom row comparison is an isomorphism of cochain complexes in MHS. -/
def geometricZeroIso :
    (X.geometricRow s 0).cochains ≅ (X.h0Row (Sp.pt s)).cochains where
  hom := (X.toH0Row s).cochainsMap
  inv := (X.fromH0Row s).cochainsMap
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply MHSCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply MHSCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- The chain-level comparison with the signed dual on path components. -/
def geometricDualIso : dualComplex (X.an (Sp.pt s)).components.chains ≅
    (MHSCat.forget.mapHomologicalComplex _).obj (X.geometricRow s 0).cochains :=
  X.dualIso (Sp.pt s) ≪≫
    (MHSCat.forget.mapHomologicalComplex _).mapIso (X.geometricZeroIso s).symm

/-- Evaluation on a generator is the value of its ordinary singular H⁰ class. -/
theorem geometricDualIso_generator (a : (X.geometricRow s 0).alternating n)
    (x : (X.level n).pt (Sp.pt s)) :
    (((X.geometricDualIso s).inv.f n) a :
      Module.Dual ℚ ((X.an (Sp.pt s)).components.Chains n))
        ((X.an (Sp.pt s)).components.generator ((X.an (Sp.pt s)).component x)) =
      Betti.value x (Cell.singleB (Sp.pt s) ℚ 0 (X.level n) a.val) :=
  X.dualIso_generator (Sp.pt s) ((X.toH0Row s).termMap n a) x

namespace Hom

variable {X Y : SFTBranches (Sp K)} (f : Hom X Y)

/-- The geometric row comparison commutes with pullback in mixed Hodge structures. -/
@[reassoc]
theorem geometricZeroIso_naturality :
    (f.rowMap (Betti.schemeFunctor s 0)).cochainsMap ≫ (X.geometricZeroIso s).hom =
      (Y.geometricZeroIso s).hom ≫ (f.rowMap (h0Functor (Sp.pt s))).cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

/-- Naturality after identifying the bottom row with the dual of signed chains. -/
@[reassoc]
theorem geometricDualIso_naturality :
    dualComplexMap (f.an (Sp.pt s)).onComponents.chainsMap ≫ (X.geometricDualIso s).hom =
      (Y.geometricDualIso s).hom ≫ (MHSCat.forget.mapHomologicalComplex _).map
        (f.rowMap (Betti.schemeFunctor s 0)).cochainsMap := by
  let F := MHSCat.forget.mapHomologicalComplex (ComplexShape.up ℕ)
  have h : F.map (f.rowMap (Betti.schemeFunctor s 0)).cochainsMap ≫
      F.map (X.geometricZeroIso s).hom =
      F.map (Y.geometricZeroIso s).hom ≫ f.h0Map (Sp.pt s) := by
    change _ = _ ≫ F.map (f.rowMap (h0Functor (Sp.pt s))).cochainsMap
    rw [← F.map_comp, ← F.map_comp, f.geometricZeroIso_naturality]
  apply (cancel_mono (F.mapIso (X.geometricZeroIso s)).hom).mp
  change (_ ≫ (X.dualIso (Sp.pt s)).hom ≫ (F.mapIso (X.geometricZeroIso s)).inv) ≫ _ =
    ((_ ≫ (F.mapIso (Y.geometricZeroIso s)).inv) ≫ F.map _) ≫ _
  change F.map _ ≫ (F.mapIso (X.geometricZeroIso s)).hom =
      (F.mapIso (Y.geometricZeroIso s)).hom ≫ _ at h
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact f.dualIso_naturality (Sp.pt s)

end Hom

end StackMHS.Boundary.SFTBranches
