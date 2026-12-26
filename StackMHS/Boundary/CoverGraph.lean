module

public import StackMHS.Boundary.Graph
public import StackMHS.Boundary.MayerVietoris
public import StackMHS.Hodge.SchemeZero

/-!
# The graph of two closed strata

Use path components of complex points, with oriented edges going from the
left stratum to the right. The identities below compare the augmented
incidence complex with restriction from the ambient scheme and the actual
Mayer–Vietoris difference on H⁰. The overlap can be disconnected, so this
includes the case of parallel edges.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] {Z X : SchFT K} (C : BinaryClosedCover Z)
  (s : K →+* ℂ) (u : Z ⟶ X)

abbrev Paths (A : SchFT K) := ZerothHomotopy (A.pt (Sp.pt s))

/-- Map of analytic path components. -/
def onPaths {A B : SchFT K} (f : A ⟶ B) : Paths s A → Paths s B :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f.an (Sp.pt s) x))
    (fun _ _ p => ZerothHomotopy.sound (p.map (f.an (Sp.pt s)).continuous))

@[simp] theorem onPaths_comp {A B D : SchFT K} (f : A ⟶ B) (g : B ⟶ D) (x : Paths s A) :
    onPaths s g (onPaths s f x) = onPaths s (f ≫ g) x := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change ZerothHomotopy.mk (((g.an (Sp.pt s)).comp (f.an (Sp.pt s))) x) =
    ZerothHomotopy.mk ((f ≫ g).an (Sp.pt s) x)
  rw [SFT.comp_an]

/-- One vertex per component of either piece, one edge per component of
the intersection, and one augmentation per component of the ambient scheme. -/
def graph : AugmentedGraph where
  Base := Paths s X
  Vertex := Paths s C.left ⊕ Paths s C.right
  Edge := Paths s C.overlap
  aug := Sum.elim (onPaths s (C.leftIn ≫ u)) (onPaths s (C.rightIn ≫ u))
  src x := .inl (onPaths s C.toLeft x)
  tgt x := .inr (onPaths s C.toRight x)
  over x := by
    change onPaths s (C.leftIn ≫ u) (onPaths s C.toLeft x) =
      onPaths s (C.rightIn ≫ u) (onPaths s C.toRight x)
    rw [onPaths_comp, onPaths_comp, ← Category.assoc, ← Category.assoc, C.comm]

/-- The signed complex of the graph of components. -/
abbrev branches := (C.graph s u).branches

theorem finite_cells (n : ℕ) : Finite ((C.branches s u).Cell n) := by
  let : Finite (C.graph s u).Base := inferInstanceAs (Finite (Paths s X))
  let : Finite (C.graph s u).Vertex :=
    inferInstanceAs (Finite (Paths s C.left ⊕ Paths s C.right))
  let : Finite (C.graph s u).Edge := inferInstanceAs (Finite (Paths s C.overlap))
  exact (C.graph s u).finite_cells n

theorem finite_chains (n : ℕ) : FiniteDimensional ℚ ((C.branches s u).chains.X n) := by
  let := C.finite_cells s u n
  exact Branches.finiteDimensional_chains (C.branches s u)

abbrev H0 (A : SchFT K) := cohom ℚ (A.pt (Sp.pt s)) 0

/-- Functions on components are precisely degree-zero singular classes. -/
def values (A : SchFT K) : H0 s A ≃ₗ[ℚ] (Paths s A → ℚ) := valueLinearEquiv

@[simp] theorem values_pull {A B : SchFT K} (f : A ⟶ B) (a : H0 s B) (x : Paths s A) :
    values s A (pullH ℚ (f.an (Sp.pt s)) 0 a) x = values s B a (onPaths s f x) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact value_pull (f.an (Sp.pt s)) a x

/-- The three term-wise identifications with Betti cohomology. -/
def ambient : (C.branches s u).cochains.X 0 ≃ₗ[ℚ] H0 s X :=
  (C.graph s u).atBase.trans (values s X).symm

def vertices : (C.branches s u).cochains.X 1 ≃ₗ[ℚ] H0 s C.left × H0 s C.right :=
  (C.graph s u).atVertex.trans <|
    (LinearEquiv.sumArrowLequivProdArrow (Paths s C.left) (Paths s C.right) ℚ ℚ).trans
      ((values s C.left).symm.prodCongr (values s C.right).symm)

def edges : (C.branches s u).cochains.X 2 ≃ₗ[ℚ] H0 s C.overlap :=
  (C.graph s u).atEdge.trans (values s C.overlap).symm

@[simp] theorem ambient_apply (a : (C.branches s u).cochains.X 0) (x : Paths s X) :
    values s X (C.ambient s u a) x = (C.graph s u).atBase a x :=
  congrFun ((values s X).apply_symm_apply _) x

@[simp] theorem vertices_apply_left (a : (C.branches s u).cochains.X 1) (x : Paths s C.left) :
    values s C.left (C.vertices s u a).1 x = (C.graph s u).atVertex a (Sum.inl x) :=
  congrFun ((values s C.left).apply_symm_apply
    (fun y => (C.graph s u).atVertex a (Sum.inl y))) x

@[simp] theorem vertices_apply_right (a : (C.branches s u).cochains.X 1) (x : Paths s C.right) :
    values s C.right (C.vertices s u a).2 x = (C.graph s u).atVertex a (Sum.inr x) :=
  congrFun ((values s C.right).apply_symm_apply
    (fun y => (C.graph s u).atVertex a (Sum.inr y))) x

@[simp] theorem edges_apply (a : (C.branches s u).cochains.X 2) (x : Paths s C.overlap) :
    values s C.overlap (C.edges s u a) x = (C.graph s u).atEdge a x :=
  congrFun ((values s C.overlap).apply_symm_apply _) x

variable [Geo.Mixed]

/-- The augmentation differential is pullback to the union followed by
simultaneous restriction. -/
theorem d_zero (a : (C.branches s u).cochains.X 0) :
    C.vertices s u ((C.branches s u).cochains.d 0 1 a) =
      C.restrict s 0 (pullH ℚ (u.an (Sp.pt s)) 0 (C.ambient s u a)) := by
  rw [C.restrict_apply]
  apply Prod.ext
  · apply (values s C.left).injective
    funext x
    rw [vertices_apply_left, singularPull_toLinearMap, values_pull, values_pull,
      onPaths_comp, ambient_apply, (C.branches s u).cochains_d]
    exact (C.graph s u).coboundary_base a (Sum.inl x)
  · apply (values s C.right).injective
    funext x
    rw [vertices_apply_right, singularPull_toLinearMap s 0 C.rightIn, values_pull, values_pull,
      onPaths_comp, ambient_apply, (C.branches s u).cochains_d]
    exact (C.graph s u).coboundary_base a (Sum.inr x)

/-- The graph incidence map recovers the right-minus-left
Mayer–Vietoris difference. -/
theorem d_one (a : (C.branches s u).cochains.X 1) :
    C.edges s u ((C.branches s u).cochains.d 1 2 a) =
      C.difference s 0 (C.vertices s u a) := by
  apply (values s C.overlap).injective
  funext x
  rw [edges_apply, difference_apply, map_sub, Pi.sub_apply,
    singularPull_toLinearMap, singularPull_toLinearMap, values_pull, values_pull,
    vertices_apply_right, vertices_apply_left, (C.branches s u).cochains_d]
  exact (C.graph s u).coboundary_vertex a x

end StackMHS.Boundary.BinaryClosedCover
