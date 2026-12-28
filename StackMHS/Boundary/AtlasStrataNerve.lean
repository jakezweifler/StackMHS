module

public import StackMHS.Boundary.AtlasStrataGroupoid
public import StackMHS.Boundary.AtlasStrataCompare
public import StackMHS.Geometry.OpenGroupoid

/-!
# Reconstruction of a Cartesian simplicial scheme from its groupoid

The reconstructed groupoid has the given object and arrow schemes.
A source pullback gives the same last-vertex pullback in every
dimension of its nerve, so the comparison extends to all simplices.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid.Cartesian

open RelativeVertices

variable {S : Scheme.{0}} {G H : GroupoidScheme S}
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
  [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

private theorem last_zero (Y : SimplicialObject (SFT S)) :
    vertex Y (Fin.last 0) = 𝟙 _ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  unfold vertex
  rw [h, op_id, Y.map_id]

private theorem tail_last (Y : SimplicialObject (SFT S)) (n : ℕ) :
    Y.map (Segal.tail n).op ≫ vertex Y (Fin.last n) = vertex Y (Fin.last (n+1)) := by
  rw [map_vertex]
  rfl

theorem lastPullback_nerveMap (f : GroupoidScheme.Hom H G)
    (hf : IsPullback (mapOver f.mapArrows) (source H) (source G) (mapOver f.mapObjects)) :
    LastPullback (nerveMap f) := by
  intro n
  induction n with
  | zero =>
    rw [last_zero, last_zero]
    exact IsPullback.of_id_snd
  | succ n ih =>
    simpa only [tail_last] using (isPullback_nerveMap_tail f hf n).paste_vert ih

/-- Regard a simplicial diagram of SFT schemes as a simplicial diagram
in the slice. -/
def inSlice (Y : SimplicialObject (SFT S)) : SimplicialObject (Over S) where
  obj i := Over.mk (Y.obj i).π
  map f := Over.homMk (Y.map f).hom (Y.map f).over
  map_id i := Over.OverMorphism.ext (congrArg SFT.Hom.hom (Y.map_id i))
  map_comp f g := Over.OverMorphism.ext (congrArg SFT.Hom.hom (Y.map_comp f g))

variable {Y : SimplicialObject (SFT S)} (u : Y ⟶ nerve G)
  (hu : ∀ {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j),
    IsPullback (u.app i) (Y.map f) ((nerve G).map f) (u.app j))

/-- The given map in the category of schemes over S. -/
def overNerve : inSlice Y ⟶ (GroupoidScheme.groupoidSimplicialScheme G).simplicialScheme where
  app i := Over.homMk (u.app i).hom (u.app i).over
  naturality _ _ f := Over.OverMorphism.ext (congrArg SFT.Hom.hom (u.naturality f))

include hu in
theorem overNerve_cartesian {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((overNerve u).app i) ((inSlice Y).map f)
      ((GroupoidScheme.groupoidSimplicialScheme G).simplicialScheme.map f)
      ((overNerve u).app j) :=
  IsPullback.of_map (Over.forget _) ((overNerve u).naturality f).symm
    (SFT.isPullback_hom (hu f))

/-- Reconstruct a scheme groupoid from the first three levels. -/
def reconstruct : GroupoidScheme S :=
  groupoid _ (overNerve u) (overNerve_cartesian u hu)

instance sftObjects : IsSFT (reconstruct u hu).objects.hom := (Y _⦋0⦌).sft
instance sftArrows : IsSFT (reconstruct u hu).arrows.hom := (Y _⦋1⦌).sft

def toBase : GroupoidScheme.Hom (reconstruct u hu) G :=
  hom _ (overNerve u) (overNerve_cartesian u hu)

theorem sourceSquare : IsPullback (mapOver (toBase u hu).mapArrows)
    (source (reconstruct u hu)) (source G) (mapOver (toBase u hu).mapObjects) :=
  mapOver_pullback (srcSquare _ (overNerve u) (overNerve_cartesian u hu))

theorem targetSquare : IsPullback (mapOver (toBase u hu).mapArrows)
    (target (reconstruct u hu)) (target G) (mapOver (toBase u hu).mapObjects) :=
  mapOver_pullback (tgtSquare _ (overNerve u) (overNerve_cartesian u hu))

private theorem vertex_src (A : SimplicialObject (SFT S)) :
    vertex A (1 : Fin 2) = A.δ (0 : Fin 2) := by
  unfold vertex SimplicialObject.δ
  congr 2
  ext i
  fin_cases i
  rfl

private theorem vertex_tgt (A : SimplicialObject (SFT S)) :
    vertex A (0 : Fin 2) = A.δ (1 : Fin 2) := by
  unfold vertex SimplicialObject.δ
  congr 2
  ext i
  fin_cases i
  rfl

theorem exists_nerveIso :
    ∃ e : nerve (reconstruct u hu) ≅ Y, e.hom ≫ u = nerveMap (toBase u hu) ∧
      e.hom.app (op ⦋0⦌) = (objectsIso (reconstruct u hu)).hom ∧
      e.hom.app (op ⦋1⦌) = (arrowsIso (reconstruct u hu)).hom := by
  let H := reconstruct u hu
  let a : (nerve H) _⦋0⦌ ≅ Y _⦋0⦌ := objectsIso H
  let b : (nerve H) _⦋1⦌ ≅ Y _⦋1⦌ := arrowsIso H
  have ha : a.hom ≫ u.app (op ⦋0⦌) = (nerveMap (toBase u hu)).app (op ⦋0⦌) := by
    rw [← cancel_mono (objectsIso G).hom, Category.assoc, nerveMap_objects]
    rfl
  have hb : b.hom ≫ u.app (op ⦋1⦌) = (nerveMap (toBase u hu)).app (op ⦋1⦌) := by
    rw [← cancel_mono (arrowsIso G).hom, Category.assoc, nerveMap_arrows]
    rfl
  have hc : LastPullback u := fun n =>
    hu (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
  refine LastPullback.exists_iso
    (lastPullback_nerveMap _ (sourceSquare u hu)) hc a ha b.hom hb ?_ ?_
  · rw [vertex_tgt, vertex_tgt]
    exact (delta_target H).symm
  · rw [vertex_src, vertex_src]
    exact (delta_source H).symm

/-- Canonical isomorphism of the reconstructed nerve to the given diagram. -/
def nerveIso : nerve (reconstruct u hu) ≅ Y :=
  (exists_nerveIso u hu).choose

@[reassoc] theorem nerveIso_hom :
    (nerveIso u hu).hom ≫ u = nerveMap (toBase u hu) :=
  (exists_nerveIso u hu).choose_spec.1

theorem nerveIso_zero :
    (nerveIso u hu).hom.app (op ⦋0⦌) = (objectsIso (reconstruct u hu)).hom :=
  (exists_nerveIso u hu).choose_spec.2.1

theorem nerveIso_one :
    (nerveIso u hu).hom.app (op ⦋1⦌) = (arrowsIso (reconstruct u hu)).hom :=
  (exists_nerveIso u hu).choose_spec.2.2

end StackMHS.Descent.Groupoid.Cartesian
