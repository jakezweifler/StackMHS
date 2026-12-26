module

public import StackMHS.Boundary.ClosedWeights
public import StackMHS.Boundary.TupleHomotopy

/-!
# The signed boundary complex of a finite closed cover

The ordered p-branch space is the p-fold Čech power over the union, with
the ambient scheme in degree zero. We keep even the repeated tuples.
Their odd stabilizers force the corresponding signed generators to vanish.
The ordinary cochains after augmentation are the usual component cochains
of the Čech nerve shifted by one.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.CechBaseChange StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z X : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (s : S.pt ℂ) (u : Z ⟶ X) {l m n : ℕ}

/-- All finite reindexings of the nonempty Čech powers, including repeats. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) : D.level n ⟶ D.level m :=
  lift D.arrow.hom (op ⦋m⦌) (D.levelBase n) (fun i => D.coord n (f i)) (fun _ => D.coord_comp n _)

@[simp, reassoc] theorem reindex_base (f : Fin (m + 1) → Fin (n + 1)) :
    D.reindex f ≫ D.levelBase m = D.levelBase n := lift_base ..

@[simp, reassoc] theorem reindex_coord (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    D.reindex f ≫ D.coord m i = D.coord n (f i) := lift_proj ..

@[simp] theorem reindex_id (n : ℕ) : D.reindex (id : Fin (n + 1) → _) = 𝟙 _ := by
  apply hom_ext D.arrow.hom (op ⦋n⦌)
  · rw [Category.id_comp]
    exact D.reindex_base _
  · intro i
    rw [Category.id_comp]
    exact D.reindex_coord _ i

@[reassoc] theorem reindex_comp (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) : D.reindex g ≫ D.reindex f = D.reindex (g ∘ f) := by
  apply hom_ext D.arrow.hom (op ⦋l⦌)
  · change _ ≫ D.levelBase l = _ ≫ D.levelBase l
    rw [Category.assoc, reindex_base, reindex_base, reindex_base]
  · intro i
    change _ ≫ D.coord l i = _ ≫ D.coord l i
    rw [Category.assoc, reindex_coord, reindex_coord, reindex_coord]
    rfl

/-- Restricting to the complement of i is the actual simplicial face map. -/
theorem reindex_face (i : Fin (n + 2)) : D.reindex i.succAbove = D.arrow.cechNerve.δ i := rfl

/-- The scheme of ordered tuples with the chosen ambient scheme in degree zero. -/
abbrev ordered (_D : ClosedFamily Z ι) (_u : Z ⟶ X) : ℕ → SFT S
  | 0 => X
  | n + 1 => _D.level n

def orderedMap (f : Fin m → Fin n) : D.ordered u n ⟶ D.ordered u m := by
  match m, n with
  | 0, 0 => exact 𝟙 X
  | 0, n + 1 => exact D.levelBase n ≫ u
  | _ + 1, 0 => exact Fin.elim0 (f 0)
  | _ + 1, _ + 1 => exact D.reindex f

theorem orderedMap_id (n : ℕ) :
    D.orderedMap u (id : Fin n → _) = 𝟙 _ := by
  cases n with
  | zero => rfl
  | succ n => exact D.reindex_id n

theorem orderedMap_comp (f : Fin l → Fin m) (g : Fin m → Fin n) :
    D.orderedMap u g ≫ D.orderedMap u f = D.orderedMap u (g ∘ f) := by
  match l, m, n with
  | 0, 0, 0 => exact Category.comp_id (𝟙 X)
  | 0, 0, n + 1 => exact Category.comp_id (D.levelBase n ≫ u)
  | _, _ + 1, 0 => exact Fin.elim0 (g 0)
  | _ + 1, 0, _ => exact Fin.elim0 (f 0)
  | 0, _ + 1, _ + 1 => exact D.reindex_base_assoc g u
  | _ + 1, _ + 1, _ + 1 => exact D.reindex_comp f g

/-- Ordered branch cells at an analytic fiber. -/
abbrev tuples : TupleDiagram.{0} where
  Cell n := ZerothHomotopy ((D.ordered u n).pt s)
  pull f := componentMap s (D.orderedMap u f)
  pull_id := by
    intro n x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    rw [D.orderedMap_id, componentMap_mk, SFT.id_an]
    rfl
  pull_comp := by
    intro l m n f g x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    rw [← D.orderedMap_comp, componentMap_mk, componentMap_mk, componentMap_mk, SFT.comp_an]
    rfl

/-- Rational chains are signed coinvariants of the ordered component cells. -/
abbrev branches := (D.tuples s u).branches

theorem finite_cells (n : ℕ) : Finite ((D.branches s u).Cell n) :=
  finitePathComponents s (D.ordered u n)

theorem finite_chains (n : ℕ) : FiniteDimensional ℚ ((D.branches s u).chains.X n) := by
  let := D.finite_cells s u n
  exact Branches.finiteDimensional_chains (D.branches s u)

/-- Discarding the ambient term and using the next degree identifies terms
of the ordinary cochains with the component cochains. -/
abbrev shiftTerm (n : ℕ) : (D.branches s u).ordinary.X (n + 1) ≅
    (componentCochains s D.arrow.cechNerve).X n := Iso.refl _

theorem shift_d (n : ℕ) :
    (D.shiftTerm s u n).hom ≫ (componentCochains s D.arrow.cechNerve).d n (n + 1) =
    (D.branches s u).ordinary.d (n + 1) (n + 2) ≫ (D.shiftTerm s u (n + 1)).hom := by
  rw [Branches.ordinary_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext x
  change (((componentCochains s D.arrow.cechNerve).d n (n + 1)).hom a :
      ZerothHomotopy ((D.level (n + 1)).pt s) → ℚ) x = (D.branches s u).d (n + 1) a x
  rw [componentCochains_d_apply, Branches.d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Branches.faceSign, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- Above degree one, adding the augmentation just shifts cohomology. -/
def shiftIso (n : ℕ) : (D.branches s u).ordinary.homology (n + 2) ≅
    (componentCochains s D.arrow.cechNerve).homology (n + 1) :=
  (D.branches s u).ordinary.homologyIsoSc' (n + 1) (n + 2) (n + 3)
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl) ≪≫
  ShortComplex.homologyMapIso (ShortComplex.isoMk (D.shiftTerm s u n)
    (D.shiftTerm s u (n + 1)) (D.shiftTerm s u (n + 2))
    (D.shift_d s u n) (D.shift_d s u (n + 1))) ≪≫
  ((componentCochains s D.arrow.cechNerve).homologyIsoSc' n (n + 1) (n + 2)
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl)).symm

end StackMHS.Boundary.ClosedFamily
