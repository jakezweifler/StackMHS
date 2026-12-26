module

public import StackMHS.Weights.ConvergenceDegreeOne
public import StackMHS.Weights.ConvergenceCellSimplicialBounds

/-!
# The kernel of restriction to vertices in H¹

For an arbitrary simplicial scheme, the cohomology in degree one of its
alternating H⁰ row injects naturally into the stabilized H¹. Its image is
the kernel of restriction to level zero. This uses only the shape of the
spectral sequence and the first step of its abutment filtration.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat HomologicalComplex

section Linear

variable {U V W : MHSCat.{0}} (f : U ⟶ V) (g : V ⟶ W)

theorem ker_post_mono [Mono g] :
    LinearMap.ker (hom (f ≫ g)).toLinearMap = LinearMap.ker (hom f).toLinearMap := by
  rw [hom_comp, MHS.Hom.comp_toLinearMap, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr ((MHSCat.mono_iff_injective g).mp inferInstance),
    Submodule.comap_bot]

theorem range_pre_epi [Epi f] :
    LinearMap.range (hom (f ≫ g)).toLinearMap = LinearMap.range (hom g).toLinearMap := by
  rw [hom_comp, MHS.Hom.comp_toLinearMap, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr ((MHSCat.epi_iff_surjective f).mp inferInstance), Submodule.map_top]

end Linear

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))

/-- The canonical stable model uses levels 0, 1 and 2 in total degree one. -/
abbrev oneAbutment :
    Abutment (sequence s Y 2) 1 (MHSCat.of (simplicialMHS s 1 Y)) :=
  CellTower.abutment s (tower 3 Y) (supported s Y _) (startsAcyclic s Y _) 1

/-- Identification of the first step with the H¹ of the H⁰ row. -/
def oneStepIso : (row s Y 0).homology 1 ≅ (oneAbutment s Y).filtration.obj 1 :=
  rowHomologyIso s Y 1 0 (by decide : 1 < 2) ≪≫ (oneAbutment s Y).oneZeroIso

/-- The edge inclusion from H¹ of the alternating H⁰ row. -/
abbrev oneLift : (row s Y 0).homology 1 ⟶ MHSCat.of (simplicialMHS s 1 Y) :=
  (oneStepIso s Y).hom ≫ (oneAbutment s Y).filtration.ι.app 1

instance : Mono (oneLift s Y) := by unfold oneLift; infer_instance

/-- Restriction to level zero, using its identification with the single cell. -/
abbrev vertexPull :
    MHSCat.of (simplicialMHS s 1 Y) ⟶ (schemeFunctor s 1).obj (op (Y _⦋0⦌)) :=
  (cellFunctor s 1).map (inc Y (show 1 ≤ 3 by decide)).op ≫
    (cellFunctor s 1).map (zeroIso Y).hom.op

/-- The kernel is the bottom row even when the vertex scheme has low weights. -/
theorem ker_vertexPull :
    LinearMap.ker (hom (vertexPull s Y)).toLinearMap =
      LinearMap.range (hom (oneLift s Y)).toLinearMap := by
  let e : (cellFunctor s 1).obj (op (partialCell Y 1)) ≅
      (cellFunctor s 1).obj (op (Cell.single (Y _⦋0⦌))) :=
    (cellFunctor s 1).mapIso (zeroIso Y).op
  have h := ker_post_mono ((cellFunctor s 1).map (inc Y (show 1 ≤ 3 by decide)).op) e.hom
  refine h.trans ?_
  refine Eq.trans ?_ (range_pre_epi (oneStepIso s Y).hom
    ((oneAbutment s Y).filtration.ι.app 1)).symm
  refine Eq.trans ?_ (CellTower.step_range s (tower 3 Y) (supported s Y _)
    (startsAcyclic s Y _) 1 1).symm
  exact CellTower.ker_restrict s (tower 3 Y) 1 1

theorem oneLift_exact :
    Function.Exact (hom (oneLift s Y)).toLinearMap (hom (vertexPull s Y)).toLinearMap :=
  LinearMap.exact_iff.mpr (ker_vertexPull s Y)

variable (f : X ⟶ Y)

/-- Restriction of the map of towers to the degree-one abutment. -/
abbrev oneAbutmentMap : (oneAbutment s Y).Hom (oneAbutment s X) :=
  CellTower.abutmentMap s (towerMap f 3) (supported s Y _) (supported s X _)
    (startsAcyclic s Y _) (startsAcyclic s X _) 1

@[reassoc]
theorem oneLift_naturality :
    homologyMap (rowPull s Y 0 f) 1 ≫ oneLift s X =
      oneLift s Y ≫ (simplicialFunctor s 1).map (Quiver.Hom.op f) := by
  let A := oneAbutment s Y
  let B := oneAbutment s X
  let φ := oneAbutmentMap s Y f
  let e := rowHomologyIso s Y 1 0 (by decide : 1 < 2)
  let d := rowHomologyIso s X 1 0 (by decide : 1 < 2)
  have hn : homologyMap (rowPull s Y 0 f) 1 ≫ d.hom =
      e.hom ≫ homologyMap (φ.pages.hom 1) (1, 0) :=
    rowHomologyIso_naturality s f 1 0 (by decide : 1 < 2)
  change _ ≫ (d.hom ≫ B.oneZeroIso.hom) ≫ B.filtration.ι.app 1 =
    ((e.hom ≫ A.oneZeroIso.hom) ≫ A.filtration.ι.app 1) ≫ φ.abutment.hom
  rw [Category.assoc d.hom, Category.assoc e.hom, ← Category.assoc, hn,
    Category.assoc, Category.assoc]
  exact congrArg (e.hom ≫ ·) (A.oneZeroι_naturality B φ)

/-- Realize the cohomology of the H⁰ row as ordinary cohomology of
the path components of the analytic simplicial diagram. -/
def componentHomologyIso (i : ℕ) :
    (componentCochains (Sp.pt s) Y).homology i ≅ MHSCat.forget.obj ((row s Y 0).homology i) :=
  homologyMapIso (componentIso s Y).symm i ≪≫ mapHomologyIso MHSCat.forget (row s Y 0) i

@[reassoc]
theorem componentHomologyIso_naturality (i : ℕ) :
    homologyMap (componentPull (Sp.pt s) f) i ≫ (componentHomologyIso s X i).hom =
      (componentHomologyIso s Y i).hom ≫ MHSCat.forget.map (homologyMap (rowPull s Y 0 f) i) := by
  let a := (MHSCat.forget.mapHomologicalComplex _).map (rowPull s Y 0 f)
  have h : componentPull (Sp.pt s) f ≫ (componentIso s X).inv = (componentIso s Y).inv ≫ a := by
    rw [← cancel_epi (componentIso s Y).hom, ← Category.assoc, ← componentIso_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have e : homologyMap (componentPull (Sp.pt s) f) i ≫
        (homologyMapIso (componentIso s X).symm i).hom =
      (homologyMapIso (componentIso s Y).symm i).hom ≫ homologyMap a i := by
    change _ ≫ homologyMap (componentIso s X).inv i = homologyMap (componentIso s Y).inv i ≫ _
    rw [← homologyMap_comp, ← homologyMap_comp, h]
  unfold componentHomologyIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, e, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (mapHomologyIso_naturality MHSCat.forget (rowPull s Y 0 f) i)

end StackMHS.Weights.SimplicialTower
