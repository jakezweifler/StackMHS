module

public import StackMHS.Duality.RelativeReynoldsHomotopy
public import StackMHS.Hodge.SimplicialPairComparison

/-!
# Restriction of relative cohomology to the vertices

A simplicial pair has a natural map in cohomology to the actual singular
group of its vertex pair. The two face restrictions agree. This follows
on the mapping cone itself, before passing to cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (X : Pair K)

/-- The same diagram, viewed as a simplicial object in pairs. -/
def levels : SimplicialObject (Arrow (SchFT K)) where
  obj p := Arrow.mk (X.hom.app p)
  map f := Arrow.homMk' (X.left.map f) (X.right.map f) (X.hom.naturality f)
  map_id p := Arrow.hom_ext _ _ (X.left.map_id p) (X.right.map_id p)
  map_comp f g := Arrow.hom_ext _ _ (X.left.map_comp f g) (X.right.map_comp f g)

def vertexMap (n : ℕ) : (single K).obj (levels X _⦋0⦌) ⟶ (truncate K n).obj X :=
  Arrow.homMk' (fromVertex n X.left) (fromVertex n X.right) (fromVertex_natural n X.hom)

@[reassoc] theorem vertexMap_inclusion {n m : ℕ} (h : n ≤ m) :
    vertexMap X n ≫ inclusion X h = vertexMap X m :=
  Arrow.hom_ext _ _ (fromVertex_incl n X.left h) (fromVertex_incl n X.right h)

abbrev vertexFace (n : ℕ) (j : Fin 2) :=
  (single K).map ((levels X).δ j) ≫ vertexMap X n

/-- The first two face maps are chain homotopic on the mapping cones. -/
def vertexFaceHomotopy (n : ℕ) :
    CellHomotopy (Cone.diagram.map (vertexFace X (n+1) 0))
      (Cone.diagram.map (vertexFace X (n+1) 1)) :=
  CellHomotopy.cone (vertexFace X (n+1) 0).w (vertexFace X (n+1) 1).w
    (faceHomotopy n X.left) (faceHomotopy n X.right) (faceHomotopy_natural n X.hom)

theorem vertexFace_eq (n : ℕ) :
    (Cone.cohomology s i).map (vertexFace X (n+1) 0).op =
      (Cone.cohomology s i).map (vertexFace X (n+1) 1).op := by
  apply MHSCat.hom_ext
  refine LinearMap.ext fun x => ?_
  exact DFunLike.congr_fun (((vertexFaceHomotopy X n).pull
    (OAI.NumberTheory.Transcendence.Betti.via (SFT.anFunctor (Sp.pt s)) ℚ)).H_eq i) x

theorem vertexFace_stable :
    (Cone.cohomology s i).map (vertexFace X (stableLevel 0 i) 0).op =
      (Cone.cohomology s i).map (vertexFace X (stableLevel 0 i) 1).op := by
  let h := Nat.le_succ (stableLevel 0 i)
  have := inclusion_isIso s i X h (stable i)
  apply (cancel_epi ((Cone.cohomology s i).map (inclusion X h).op)).mp
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, vertexFace, vertexFace,
    Category.assoc, Category.assoc, vertexMap_inclusion]
  exact vertexFace_eq s i X _

/-- Restriction to the vertex pair with its actual mixed Hodge structure. -/
def vertex :
    (cohomology s i).obj (op X) ⟶ (relativeFunctor s i).obj (op (levels X _⦋0⦌)) :=
  (Cone.cohomology s i).map (vertexMap X (stableLevel 0 i)).op ≫
    (singlePairIso s i).hom.app (op (levels X _⦋0⦌))

theorem vertex_face (j : Fin 2) :
    vertex s i X ≫ (relativeFunctor s i).map ((levels X).δ j).op =
      (Cone.cohomology s i).map (vertexFace X (stableLevel 0 i) j).op ≫
        (singlePairIso s i).hom.app (op (levels X _⦋1⦌)) := by
  rw [vertex, Category.assoc, ← (singlePairIso s i).hom.naturality, vertexFace, op_comp,
    Functor.map_comp, Category.assoc]
  rfl

theorem vertex_condition :
    vertex s i X ≫ (relativeFunctor s i).map ((levels X).δ (0 : Fin 2)).op =
      vertex s i X ≫ (relativeFunctor s i).map ((levels X).δ (1 : Fin 2)).op := by
  rw [vertex_face, vertex_face, vertexFace_stable]


variable (Y : SimplicialObject (SchFT K))

/-- Absolute restriction to vertices, in arbitrary integer degree. -/
def absoluteVertex :
    (simplicialFunctor s i).obj (op Y) ⟶ MHSCat.of (singularMHS s i (Y _⦋0⦌)) :=
  (cellFunctor s i).map (fromVertex (stableLevel 0 i) Y).op ≫ (singleIso s i _).hom

theorem absoluteVertex_eq :
    absoluteVertex s i Y =
      ((cellFunctor s i).map (incl Y (Nat.zero_le (stableLevel 0 i))).op ≫
        (cellFunctor s i).map (zeroIso Y).hom.op) ≫ (singleIso s i _).hom := by
  erw [absoluteVertex, fromVertex, op_comp, Functor.map_comp]
  rfl

@[reassoc] theorem absoluteVertex_natural {Z : SimplicialObject (SchFT K)} (f : Y ⟶ Z) :
    (simplicialFunctor s i).map f.op ≫ absoluteVertex s i Y =
      absoluteVertex s i Z ≫ MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) := by
  have h := congrArg (fun z => (cellFunctor s i).map z.op)
    (fromVertex_natural (stableLevel 0 i) f)
  simp only [op_comp, Functor.map_comp] at h
  have e : (cellFunctor s i).map (Cell.singleMap (f.app (op ⦋0⦌))).op ≫
      (singleIso s i _).hom = (singleIso s i _).hom ≫
        MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) :=
    MHSCat.hom_ext (LinearMap.ext (Cell.singleB_pullB _ _ _ _))
  unfold absoluteVertex
  erw [← Category.assoc, h, Category.assoc, e, Category.assoc]
  rfl

@[reassoc] theorem vertex_projection :
    vertex s i X ≫ MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) =
      (projection s i).app (op X) ≫ absoluteVertex s i X.right := by
  let M := (single K).obj (levels X _⦋0⦌)
  have h : (singlePairIso s i).hom.app (op (levels X _⦋0⦌)) ≫
      MHSCat.ofHom (relativeProjection s i (levels X _⦋0⦌).hom) =
      (Cone.projection s i).app (op M) ≫ (singleIso s i (X.right _⦋0⦌)).hom :=
    MHSCat.hom_ext (LinearMap.ext (Cell.πH_pairB (Sp.pt s) ℚ (levels X _⦋0⦌).hom i))
  erw [vertex, Category.assoc, h, ← Category.assoc,
    (Cone.projection s i).naturality (vertexMap X (stableLevel 0 i)).op, Category.assoc]

variable {j : ℤ} (e : i + 1 = j)

theorem adjacent_fromVertex (e : i + 1 = j) :
    (adjacent s i e).hom.app (op Y) ≫ (cellFunctor s i).map (fromVertex (stableLevel 0 j) Y).op =
      (cellFunctor s i).map (fromVertex (stableLevel 0 i) Y).op := by
  have hi := stable j
  let h : stableLevel 0 i ≤ stableLevel 0 j := stableLevel_le.mpr (by omega)
  let a := (adjacent s i e).app (op Y)
  apply (cancel_epi a.inv).mp
  change a.inv ≫ a.hom ≫ _ = (cellFunctor s i).map (incl Y h).op ≫ _
  erw [Iso.inv_hom_id_assoc, ← Functor.map_comp, ← op_comp, fromVertex_incl]
  rfl

@[reassoc] theorem connecting_vertex :
    (connecting s i e).app (op X) ≫ vertex s j X =
      absoluteVertex s i X.left ≫ MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) := by
  let M := (single K).obj (levels X _⦋0⦌)
  have h : (Cone.connecting s i e).app (op M) ≫
      (singlePairIso s j).hom.app (op (levels X _⦋0⦌)) =
      (singleIso s i (X.left _⦋0⦌)).hom ≫
        MHSCat.ofHom (relativeDelta s i (levels X _⦋0⦌).hom e) :=
    MHSCat.hom_ext (LinearMap.ext (Cell.pairB_δB (Sp.pt s) ℚ (levels X _⦋0⦌).hom e))
  change ((adjacent s i e).hom.app (op X.left) ≫
    (Cone.connecting s i e).app (op ((truncate K (stableLevel 0 j)).obj X))) ≫ _ = _
  erw [vertex, Category.assoc, ← Category.assoc ((Cone.connecting s i e).app _),
    ← (Cone.connecting s i e).naturality (vertexMap X (stableLevel 0 j)).op, Category.assoc]
  erw [h, ← Category.assoc, adjacent_fromVertex, absoluteVertex, Category.assoc]
  rfl

end StackMHS.Betti.SimplicialPair
