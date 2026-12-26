module

public import StackMHS.Hodge.FiniteDescent
public import StackMHS.Hodge.SchemeFunctor
public import StackMHS.Weights.ConvergenceCellSimplicialEdge
public import StackMHS.Weights.ConvergenceCellSimplicialMap

/-!
# Finite-group descent for simplicial schemes

Suppose an invariant map with a finite group acting on its source
identifies cohomology of each target level with invariants of the
source level. The same holds on every finite truncation and on stable
cohomology. The proof uses naturality of the exact sequence for
consecutive stages and the comparison of the cone with a shifted cell.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS.FiniteDescent

variable {K : Type} [Field K] (s : K →+* ℂ) (p : ℕ) (i : ℤ) {j : ℤ}

/-- The functor of the first p levels, including the empty stage for p=0. -/
def partialDiagram : SimplicialObject (SchFT K) ⥤ Cell (SchFT K) where
  obj X := partialCell X p
  map f := atStage f p
  map_id _ := atStage_id _ _
  map_comp _ _ := atStage_comp _ _ _

/-- The functorial cone of adding level p. -/
def relativeDiagram : SimplicialObject (SchFT K) ⥤ Cell (SchFT K) where
  obj X := piece X p
  map f := Cell.coneMap _ _ _ _ (inc_naturality f (Nat.le_succ p))
  map_id X := by simp only [atStage_id, Cell.coneMap_id]
  map_comp f g := by simp only [Cell.coneMap_comp, atStage_comp]

def stage := (partialDiagram p (K := K)).op ⋙ cellFunctor s i
def relative := (relativeDiagram p (K := K)).op ⋙ cellFunctor s i
abbrev evalAt := (evaluation _ (SchFT K)).obj (op ⦋p⦌)
abbrev level := (evalAt (K := K) p).op ⋙ schemeCohomology s i

theorem pull_square {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ MHSCat.{0})
    {A B D E : C} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ E} {d : E ⟶ D}
    (h : a ≫ b = c ≫ d) : F.map b.op ≫ F.map a.op = F.map d.op ≫ F.map c.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]

/-- The first arrow in the cohomology exact sequence. -/
def fromRelative : relative s p i ⟶ stage s (p+1) i where
  app X := MHSCat.ofHom (cellPull s i (Cell.inCone (inc X.unop (Nat.le_succ p))))
  naturality _ _ f := pull_square (cellFunctor s i)
    (Cell.inCone_coneMap _ _ _ _ (inc_naturality f.unop (Nat.le_succ p)))

/-- Forget the last level. -/
def forgetLast : stage s (p+1) i ⟶ stage s p i where
  app X := MHSCat.ofHom (cellPull s i (inc X.unop (Nat.le_succ p)))
  naturality X Y f := by
    let F := cellFunctor s i
    change F.map (atStage f.unop (p+1)).op ≫ F.map (inc Y.unop (Nat.le_succ p)).op =
      F.map (inc X.unop (Nat.le_succ p)).op ≫ F.map (atStage f.unop p).op
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, inc_naturality]

def connecting (e : i + 1 = j) : stage s p i ⟶ relative s p j where
  app X := MHSCat.ofHom (cellDelta s i (inc X.unop (Nat.le_succ p)) e)
  naturality _ _ f := MHSCat.hom_ext (LinearMap.ext
    (Cell.δS_pullS (SFT.anFunctor (Sp.pt s)) ℚ _ _ _ _
      (inc_naturality f.unop (Nat.le_succ p)) e))

/-- Relative cohomology is the ordinary cohomology of the new level,
shifted by its simplicial degree. -/
def relativeIso : level s p (i - p) ≅ relative s p i := by
  let L := (evalAt (K := K) p).op
  let T := L ⋙ (Cell.singleFunctor (SchFT K)).op
  let E := Functor.isoWhiskerLeft L (singleNatIso s (i - p)).symm
  let D := Functor.isoWhiskerLeft T (cellShiftNatIso s (show (p : ℤ) + (i - p) = i by omega)).symm
  refine E ≪≫ D ≪≫ NatIso.ofComponents (fun X => pieceIso s X.unop p i) ?_
  intro X Y f
  exact pull_square (cellFunctor s i) (pieceProjection_naturality f.unop p).symm

variable {G : Type} [Group G] [Finite G] (A : OrbitMap G (SimplicialObject (SchFT K)))
    (h : ∀ p i, A.Descends (level s p i))

include h in
theorem stage_descends : A.Descends (stage s p i) := by
  induction p generalizing i with
  | zero =>
    have e : A.restriction (stage s 0 i) =
        (LinearMap.id : (cellFunctor s i).obj (op (Cell.empty _)) →ₗ[ℚ] _) := by
      change (MHSCat.hom ((cellFunctor s i).map (𝟙 (op (Cell.empty _))))).toLinearMap = _
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact ⟨fun _ _ he => by rw [e] at he; exact he, fun x _ => ⟨x, by rw [e]; rfl⟩⟩
  | succ p ih =>
    let e : i - 1 + 1 = i := by omega
    apply OrbitMap.five (connecting s p (i-1) e) (fromRelative s p i)
      (forgetLast s p i) (connecting s p i rfl)
    · exact fun X => exact_delta_pull s (inc X (Nat.le_succ p)) _ e
    · exact fun X => exact_pull_pull s (inc X (Nat.le_succ p)) _
    · exact fun X => exact_pull_delta s (inc X (Nat.le_succ p)) _ rfl
    · exact ih _
    · exact (h p _).of_iso (relativeIso s p i)
    · exact ih _
    · exact (h p _).of_iso (relativeIso s p (i+1))

include h in
theorem stable_descends : A.Descends (simplicialFunctor s i) :=
  stage_descends s (Descent.SimplicialCell.stableLevel 0 i + 1) i A h

end StackMHS.FiniteDescent
