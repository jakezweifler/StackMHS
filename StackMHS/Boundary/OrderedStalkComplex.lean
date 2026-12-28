module

public import StackMHS.Boundary.OrderedStalkGeometry
public import StackMHS.Boundary.TupleHomotopy
public import StackMHS.Boundary.Subcomplex

/-!
# Exactness of the augmented ordered branch fibres

The complex of all tuples is contracted by prepending any fixed lift,
including the augmentation in degree zero. We transport the universal
contraction along evaluation, so no numbering of the lifts is needed.
The signed projection is a homotopy equivalence by `TupleHomotopy`.
The remaining repeated tuples have transpositions in their stabilizers
and disappear from signed chains.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace StackMHS.Boundary.OrderedStalk

section AllTuples

variable (L : Type u)

/-- All tuples of labels, allowing repetitions. -/
abbrev tuples : TupleDiagram.{u} where
  Cell m := Fin m → L
  pull f t := t ∘ f
  pull_id _ := rfl
  pull_comp _ _ _ := rfl

variable {L} (v : L) {n : ℕ}

/-- Prepend the chosen branch to a tuple. -/
def prepend (n : ℕ) (a : (Fin (n + 1) → L) → ℚ) (t : Fin n → L) : ℚ :=
  a (Fin.cons (α := fun _ => L) v t)

/-- Evaluate the contraction of the standard model at a tuple of arbitrary labels. -/
theorem prepend_d (a : (Fin (n + 1) → L) → ℚ) :
    prepend v (n + 1) ((tuples L).branches.d (n + 1) a) =
      a - (tuples L).branches.d n (prepend v n a) := by
  funext t
  let x : Fin (n + 2) → L := Fin.cons (α := fun _ => L) v t
  have h (m : ℕ) (b : (Fin (m + 1) → L) → ℚ) :
      TupleDiagram.cone (0 : Fin (n + 2)) m ((tuples L).evaluate x (m + 1) b) =
        (tuples L).evaluate x m (prepend v m b) := by
    funext f
    change b (x ∘ Fin.cons (α := fun _ => Fin (n + 2)) 0 f) = b (Fin.cons v (x ∘ f))
    congr 1
    funext i
    cases i using Fin.cases <;> simp [x]
  have he := TupleDiagram.cone_d (0 : Fin (n + 2)) ((tuples L).evaluate x (n + 1) a)
  rw [← TupleDiagram.evaluate_d, h, h, ← TupleDiagram.evaluate_d, ← map_sub] at he
  have ht : (tuples L).pull Fin.succ x = t := by
    funext i
    change x i.succ = t i
    simp [x]
  have e := congrFun he Fin.succ
  rw [TupleDiagram.evaluate_apply, TupleDiagram.evaluate_apply, ht] at e
  exact e

/-- The ordinary augmented tuple complex is exact over any nonempty fibre. -/
theorem tuples_exact (v : L) (n : ℕ) : (tuples L).branches.ordinary.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  let a : (Fin n → L) → ℚ := (tuples L).branches.ordinary.iCycles n z
  have hd : (tuples L).branches.d n a = 0 := by
    have h := cycle_d (tuples L).branches.ordinary n (n + 1) z
    rw [Branches.ordinary_d] at h
    exact h
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    change (0 : (Fin 0 → L) → ℚ) = a
    funext t
    let b : Fin 1 → L := fun _ => v
    have he := congrFun hd b
    rw [Branches.d_apply, Fin.sum_univ_one, Subsingleton.elim ((tuples L).branches.face 0 b) t]
      at he
    simpa [Branches.faceSign] using he.symm
  | succ n =>
    have hp : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
    rw [hp]
    refine ⟨prepend v n a, ?_⟩
    rw [Branches.ordinary_d]
    have h := prepend_d v a
    rw [hd, show prepend v (n + 1) 0 = 0 from rfl] at h
    exact (sub_eq_zero.mp h.symm).symm

/-- An empty fibre has no tuples of positive arity. -/
theorem tuples_exact_empty (L : Type u) [IsEmpty L] (n : ℕ) :
    (tuples L).branches.ordinary.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact funext fun t => isEmptyElim (t 0)

/-- Over an empty fibre only the rational augmentation remains. -/
def emptyAugmentation (L : Type u) [IsEmpty L] :
    (tuples L).branches.ordinary.homology 0 ≃ₗ[ℚ] ℚ := by
  let K := (tuples L).branches.ordinary
  have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (fun n => Nat.succ_ne_zero n)
  have hn : (ComplexShape.up ℕ).next 0 = 1 := (ComplexShape.up ℕ).next_eq' rfl
  have hi : K.d 0 0 = 0 := K.shape _ _ (fun h => Nat.succ_ne_zero _ h)
  have ho : K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact funext fun t => isEmptyElim (t 0)
  exact ((K.isoHomologyπ 0 0 hp hi).symm ≪≫ K.iCyclesIso 0 1 hn ho).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 0 → L) ℚ ℚ)

end AllTuples

variable {B X : Scheme.{u}} (ν : B ⟶ X) {Ω : Type u} [Field Ω] (x : Sp Ω ⟶ X)
    [IsSeparated ν] [Unramified ν]

/-- Send an ordered branch fibre to its tuple of lifts. -/
def tupleInclusion : Branches.Hom (branches ν x) (tuples (labels ν x)).branches where
  app n a := embeddingEquiv ν x n a
  naturality ι a := congrArg DFunLike.coe (embeddingEquiv_pull ν x ι a)

theorem tupleInclusion_injective (n : ℕ) :
    Function.Injective ((tupleInclusion ν x).app n) := by
  intro a b h
  exact (embeddingEquiv ν x n).injective (Function.Embedding.ext (congrFun h))

theorem repeat_generator_zero (n : ℕ) (t : Fin n → labels ν x)
    (ht : t ∉ Set.range ((tupleInclusion ν x).app n)) :
    (tuples (labels ν x)).branches.generator t = 0 := by
  have hn : ¬ Function.Injective t := by
    intro h
    obtain ⟨a, ha⟩ := (embeddingEquiv ν x n).surjective ⟨t, h⟩
    exact ht ⟨a, congrArg DFunLike.coe ha⟩
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hn
  apply Branches.generator_eq_zero_of_odd _ (Branches.permSign_swap hij)
  funext k
  change t ((Equiv.swap i j).symm k) = t k
  by_cases hki : k = i
  · subst k
    simpa using he.symm
  by_cases hkj : k = j
  · subst k
    simpa using he
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The comparison of signed chains retains the actual augmented stalk. -/
def chainsIso : (branches ν x).chains ≅ (tuples (labels ν x)).branches.chains :=
  (tupleInclusion ν x).chainsIso (tupleInclusion_injective ν x) (repeat_generator_zero ν x)

/-- Under evaluation and signed averaging, ordinary tuples and the actual
ordered distinct lifts have canonically isomorphic cohomology. -/
def ordinaryIso (n : ℕ) :
    (branches ν x).cochains.homology n ≅ (tuples (labels ν x)).branches.ordinary.homology n :=
  HomologicalComplex.homologyMapIso ((branches ν x).dualIso.symm ≪≫
    (dualComplexIso (chainsIso ν x)).symm ≪≫ (tuples (labels ν x)).branches.dualIso) n ≪≫
    (tuples (labels ν x)).signedIso n

theorem exact_of_label (b : labels ν x) (n : ℕ) : (branches ν x).cochains.ExactAt n :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((tuples_exact b n).isZero_homology.of_iso (ordinaryIso ν x n))

theorem exact_of_empty [IsEmpty (labels ν x)] (n : ℕ) :
    (branches ν x).cochains.ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((tuples_exact_empty (labels ν x) n).isZero_homology.of_iso (ordinaryIso ν x (n + 1)))

def augmentationOfEmpty [IsEmpty (labels ν x)] : (branches ν x).cochains.homology 0 ≃ₗ[ℚ] ℚ :=
  (ordinaryIso ν x 0).toLinearEquiv.trans (emptyAugmentation _)

end StackMHS.Boundary.OrderedStalk
