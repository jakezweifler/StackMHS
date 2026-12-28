module

public import StackMHS.Betti.DenseIrreducible
public import Mathlib.Topology.Connected.TotallyDisconnected
import StackMHS.Betti.An.Eval
import StackMHS.Betti.An.Set

/-!
# Analytic path components and Zariski connected components

For separated schemes of finite type over ℂ, the map sending a point
to its support induces a natural bijection on components. On each
irreducible component we use resolution and analytic paths. Intersections
of irreducible components are closed and have complex points whenever
nonempty. Thus reachability by paths is constant on Zariski connected
components.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Set AlgebraicGeometry
open StackMHS.Weights.SimplicialTower

namespace StackMHS.Betti

/-- Two complex points supported on the same connected component can be
joined by an analytic path. -/
theorem joined_of_connectedComponent (X : SchFT ℂ) (x y : X.pt complexBasePoint)
    (h : y.val.support ∈ connectedComponent x.val.support) : Joined x y := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  let P (Z : Set X.X) := ∃ z : X.pt complexBasePoint, z.val.support ∈ Z ∧ Joined x z
  let C := {Z | Z ∈ irreducibleComponents X.X ∧ P Z}
  let D := {Z | Z ∈ irreducibleComponents X.X ∧ ¬ P Z}
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X.X)
  have hC : IsClosed (⋃₀ C) := (hfin.subset (show C ⊆ _ from fun _ h => h.1)).isClosed_sUnion
    (fun Z h => isClosed_of_mem_irreducibleComponents _ h.1)
  have hD : IsClosed (⋃₀ D) := (hfin.subset (show D ⊆ _ from fun _ h => h.1)).isClosed_sUnion
    (fun Z h => isClosed_of_mem_irreducibleComponents _ h.1)
  have hcover : connectedComponent x.val.support ⊆ ⋃₀ C ∪ ⋃₀ D := by
    intro u _
    by_cases hu : P (irreducibleComponent u)
    · exact Or.inl ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents u, hu⟩,
        mem_irreducibleComponent⟩
    · exact Or.inr ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents u, hu⟩,
        mem_irreducibleComponent⟩
  have hj (Z : Set X.X) (hz : Z ∈ C) (t : X.pt complexBasePoint)
      (ht : t.val.support ∈ Z) : Joined x t := by
    obtain ⟨z, hz', hj⟩ := hz.2
    exact hj.trans (irreducible_closed_joined X (isClosed_of_mem_irreducibleComponents _ hz.1)
      hz.1.1 z t hz' ht)
  rcases hcover h with ⟨Z, hz, hy⟩ | hy
  · exact hj _ hz y hy
  have hx : x.val.support ∈ ⋃₀ C := ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents _,
    x, mem_irreducibleComponent, Joined.refl _⟩, mem_irreducibleComponent⟩
  obtain ⟨v, _, ⟨V, hv, hV⟩, ⟨W, hw, hW⟩⟩ :=
    isPreconnected_closed_iff.mp isConnected_connectedComponent.isPreconnected _ _ hC hD hcover
      ⟨_, mem_connectedComponent, hx⟩ ⟨_, h, hy⟩
  obtain ⟨t, ht, ht'⟩ := exists_pt_locallyClosed X
    (show (V ∩ W).Nonempty from ⟨v, hV, hW⟩)
    ((isClosed_of_mem_irreducibleComponents _ hv.1).inter
      (isClosed_of_mem_irreducibleComponents _ hw.1)).isLocallyClosed
  exact (hw.2 ⟨t, ht', hj V hv t ht⟩).elim

/-- A path in complex points exists exactly when the supports lie in one
Zariski connected component. -/
theorem joined_iff_connectedComponent (X : SchFT ℂ) (x y : X.pt complexBasePoint) :
    Joined x y ↔ y.val.support ∈ connectedComponent x.val.support :=
  ⟨fun h => pathComponent_subset_component _ (h.map (X.π.anSupport complexBasePoint).continuous),
    joined_of_connectedComponent X x y⟩

/-- The continuous support map on complex points induces an equivalence
between analytic path components and Zariski connected components. -/
def complexComponents (X : SchFT ℂ) :
    ZerothHomotopy (X.pt complexBasePoint) ≃ ConnectedComponents X.X := by
  refine Equiv.ofBijective
    ((X.π.anSupport complexBasePoint).continuous.connectedComponentsMap ∘
      ZerothHomotopy.toConnectedComponents) ⟨?_, ?_⟩
  · intro a b e
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact Quotient.sound (joined_of_connectedComponent X x y
      (ConnectedComponents.coe_eq_coe'.mp e.symm))
  · intro b
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain ⟨x, hx⟩ := exists_pt_locallyClosed X
      (show (connectedComponent z).Nonempty from ⟨_, mem_connectedComponent⟩)
      isClosed_connectedComponent.isLocallyClosed
    exact ⟨.mk x, ConnectedComponents.coe_eq_coe'.mpr hx⟩

@[simp]
theorem complexComponents_mk (X : SchFT ℂ) (x : X.pt complexBasePoint) :
    complexComponents X (.mk x) = ConnectedComponents.mk x.val.support := rfl

/-- The comparison commutes with the maps in the weight-zero cochains. -/
theorem complexComponents_naturality {X Y : SchFT ℂ} (f : X ⟶ Y)
    (a : ZerothHomotopy (X.pt complexBasePoint)) :
    complexComponents Y (componentMap complexBasePoint f a) =
      f.hom.continuous.connectedComponentsMap (complexComponents X a) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  rfl

end StackMHS.Betti
