module

public import StackMHS.Boundary.FiniteClosedDescent
public import StackMHS.Hodge.Bisimplicial
public import StackMHS.Geometry.Mixed

/-!
# Descent of mixed Hodge structures for finite unramified covers

The ordinary Čech pullback gives an isomorphism on mixed Hodge
structures. Applied in each degree of a simplicial scheme this also
identifies its cohomology with the stable bisimplicial totalization.
The finite unramified maps may vary along the simplicial diagram.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialBetti StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Boundary.FiniteClosedDescent

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

section Single

variable (p : Arrow (SchFT K)) [IsFinite p.hom.hom] [Unramified p.hom.hom]
    [Surjective p.hom.hom]

/-- Pullback from the augmented point to the ordinary Čech nerve. -/
def schemeIso :
    (schemeFunctor s i).obj (op p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  descentIso s i p.augmentedCechNerve (bijective_comparison (Sp.pt s) ℚ i p)

/-- Use the actual singular group as the domain of the same comparison. -/
def singularIso :
    MHSCat.of (singularMHS s i p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  (singleIso s i p.right).symm ≪≫ schemeIso s i p

theorem singularIso_hom :
    (MHSCat.hom (singularIso s i p).hom).toLinearMap =
      comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i p.augmentedCechNerve := by
  let M := cellMHS (Cell.single p.right) s i
  apply LinearMap.ext
  intro x
  exact congrArg (MHSCat.hom (augmentationMap s i p.augmentedCechNerve))
    (M.transportFrom_apply (Cell.singleB (Sp.pt s) ℚ i p.right) x)

variable {p} {q : Arrow (SchFT K)} [IsFinite q.hom.hom] [Unramified q.hom.hom]
    [Surjective q.hom.hom]

@[reassoc] theorem schemeIso_natural (f : p ⟶ q) :
    (schemeIso s i q).hom ≫ (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      (schemeFunctor s i).map f.right.op ≫ (schemeIso s i p).hom :=
  augmentationMap_natural s i (Arrow.mapAugmentedCechNerve f)

@[reassoc] theorem singularIso_natural (f : p ⟶ q) :
    (singularIso s i q).hom ≫ (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      MHSCat.ofHom (singularPull s i f.right) ≫ (singularIso s i p).hom := by
  have h : (schemeFunctor s i).map f.right.op ≫ (singleIso s i p.right).hom =
      (singleIso s i q.right).hom ≫ MHSCat.ofHom (singularPull s i f.right) :=
    MHSCat.hom_ext (LinearMap.ext (Cell.singleB_pullB (Sp.pt s) ℚ i f.right))
  simp only [singularIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [schemeIso_natural, ← cancel_epi (singleIso s i q.right).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

end Single

section Rows

variable (p : SimplicialObject (Arrow (SchFT K)))
    [∀ n : ℕ, IsFinite (p _⦋n⦌).hom.hom] [∀ n : ℕ, Unramified (p _⦋n⦌).hom.hom]
    [∀ n : ℕ, Surjective (p _⦋n⦌).hom.hom]

/-- Rowwise Čech resolution, already in the category of mixed Hodge structures. -/
def rowsIso :
    (simplicialFunctor s i).obj (op (p ⋙ Arrow.rightFunc)) ≅
      (bisimplicialFunctor s i).obj (op (p ⋙ SimplicialObject.cechNerve)) :=
  rowDescentIso s i (p ⋙ SimplicialObject.augmentedCechNerve)
    (fun n j => bijective_comparison (Sp.pt s) ℚ j (p _⦋n⦌))

theorem rowsIso_hom :
    (rowsIso s i p).hom = rowComparison s i (p ⋙ SimplicialObject.augmentedCechNerve) := rfl

variable {p} {q : SimplicialObject (Arrow (SchFT K))}
    [∀ n : ℕ, IsFinite (q _⦋n⦌).hom.hom] [∀ n : ℕ, Unramified (q _⦋n⦌).hom.hom]
    [∀ n : ℕ, Surjective (q _⦋n⦌).hom.hom]

@[reassoc] theorem rowsIso_natural (f : p ⟶ q) :
    (rowsIso s i q).hom ≫
      (bisimplicialFunctor s i).map (Functor.whiskerRight f SimplicialObject.cechNerve).op =
      (simplicialFunctor s i).map (Functor.whiskerRight f Arrow.rightFunc).op ≫
        (rowsIso s i p).hom :=
  rowComparison_natural s i (Functor.whiskerRight f SimplicialObject.augmentedCechNerve)

end Rows

end StackMHS.Boundary.FiniteClosedDescent
