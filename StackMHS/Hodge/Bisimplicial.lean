module

public import StackMHS.Hodge.SchemeDescent
public import StackMHS.Descent.BisimplicialBetti
public import StackMHS.Descent.Transpose

/-!
# Descent in one direction of a bisimplicial scheme

In degree i, truncate both directions at max(0,i+1). The totalization
is a finite formal cell and the row augmentation is a cell morphism.
The rational row comparisons detect when this morphism is an MHS
isomorphism. No compatible system of sections is needed. Interchange
of the two directions acts on summand (p,q) with sign (−1)^(pq).
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent
open StackMHS.Descent.SimplicialCell (stableLevel)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {Y Z : SimplicialObject (SimplicialObject (SchFT K))}

def bisimplicialMHS (Y : SimplicialObject (SimplicialObject (SchFT K))) :
    MHS (Bisimplicial.HS (SFT.anFunctor (Sp.pt s)) ℚ Y i) :=
  cellMHS (Bisimplicial.obj (stableLevel 0 i) (stableLevel 0 i) Y) s i

def bisimplicialFunctor :
    (SimplicialObject (SimplicialObject (SchFT K)))ᵒᵖ ⥤ MHSCat.{0} :=
  (Bisimplicial.functor (SchFT K) (stableLevel 0 i) (stableLevel 0 i)).op ⋙ cellFunctor s i

theorem bisimplicialFunctor_map (f : Y ⟶ Z) :
    (MHSCat.hom ((bisimplicialFunctor s i).map f.op)).toLinearMap =
      Bisimplicial.pullS (SFT.anFunctor (Sp.pt s)) ℚ i f := rfl

/-- Pull back by signed transposition. -/
def transposeIso (Y : SimplicialObject (SimplicialObject (SchFT K))) :
    (bisimplicialFunctor s i).obj (op Y.flip) ≅ (bisimplicialFunctor s i).obj (op Y) :=
  (cellFunctor s i).mapIso (Bisimplicial.transpose (stableLevel 0 i) (stableLevel 0 i) Y).op

theorem transposeIso_natural (f : Y ⟶ Z) :
    (transposeIso s i Z).hom ≫ (bisimplicialFunctor s i).map f.op =
      (bisimplicialFunctor s i).map ((flipFunctor _ _ _).map f).op ≫
        (transposeIso s i Y).hom := by
  let n := stableLevel 0 i
  let F := cellFunctor s i
  exact (F.map_comp (Bisimplicial.transpose n n Z).hom.op (Bisimplicial.map n n f).op).symm.trans <|
    (congrArg (fun g => F.map (Quiver.Hom.op g)) (Bisimplicial.transpose_natural n n f)).trans <|
      F.map_comp _ _

theorem transposeIso_twice (Y : SimplicialObject (SimplicialObject (SchFT K))) :
    (transposeIso s i Y.flip).hom ≫ (transposeIso s i Y).hom = 𝟙 _ := by
  let n := stableLevel 0 i
  let F := cellFunctor s i
  exact (F.map_comp (Bisimplicial.transpose n n Y.flip).hom.op
    (Bisimplicial.transpose n n Y).hom.op).symm.trans <|
      (congrArg (fun g => F.map (Quiver.Hom.op g)) (Bisimplicial.transpose_transpose n n Y)).trans <|
        F.map_id _

variable (X : SimplicialObject (SimplicialObject.Augmented (SchFT K)))

/-- The ordinary cohomology pullback induced by augmenting each row. -/
def rowComparison :
    (simplicialFunctor s i).obj (op (X ⋙ point)) ⟶
      (bisimplicialFunctor s i).obj (op (X ⋙ drop)) :=
  MHSCat.ofHom (cellPull s i (Bisimplicial.augmentation X (stableLevel 0 i) (stableLevel 0 i)))

theorem rowComparison_natural {X X' : SimplicialObject (SimplicialObject.Augmented (SchFT K))}
    (f : X ⟶ X') :
    rowComparison s i X' ≫ (bisimplicialFunctor s i).map (Functor.whiskerRight f drop).op =
      (simplicialFunctor s i).map (Functor.whiskerRight f point).op ≫ rowComparison s i X :=
  MHSCat.hom_ext (LinearMap.ext
    (Bisimplicial.comparisonS_natural (SFT.anFunctor (Sp.pt s)) ℚ i f))

theorem rowComparison_isIso_iff :
    IsIso (rowComparison s i X) ↔
      Function.Bijective (Bisimplicial.comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X) :=
  MHSCat.isIso_iff_bijective _

/-- Descent on the rows suffices for descent in the stable degree. -/
def rowDescentIso
    (h : ∀ n : ℕ, ∀ q : ℤ, Function.Bijective
      (SimplicialBetti.comparisonS (SFT.anFunctor (Sp.pt s)) ℚ q (X _⦋n⦌))) :
    (simplicialFunctor s i).obj (op (X ⋙ point)) ≅
      (bisimplicialFunctor s i).obj (op (X ⋙ drop)) := by
  have := (rowComparison_isIso_iff s i X).mpr
    (Bisimplicial.bijective_comparisonS _ ℚ i X h)
  exact asIso (rowComparison s i X)

variable (p : ℕ → Arrow (SchFT K))

def etaleRowsIso [∀ n, Surjective (p n).hom.hom] [∀ n, Etale (p n).hom.hom]
    (e : ∀ n : ℕ, X _⦋n⦌ ≅ (p n).augmentedCechNerve) :
    (simplicialFunctor s i).obj (op (X ⋙ point)) ≅
      (bisimplicialFunctor s i).obj (op (X ⋙ drop)) :=
  rowDescentIso s i X fun n q => SchemeDescent.bijective_of_etale (Sp.pt s) ℚ q _ (p n) (e n)

def smoothRowsIso [∀ n, Surjective (p n).hom.hom] [∀ n, Smooth (p n).hom.hom]
    (e : ∀ n : ℕ, X _⦋n⦌ ≅ (p n).augmentedCechNerve) :
    (simplicialFunctor s i).obj (op (X ⋙ point)) ≅
      (bisimplicialFunctor s i).obj (op (X ⋙ drop)) :=
  rowDescentIso s i X fun n q => SchemeDescent.bijective_of_smooth (Sp.pt s) ℚ q _ (p n) (e n)

end StackMHS.Betti
