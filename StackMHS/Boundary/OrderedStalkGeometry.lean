module

public import StackMHS.Boundary.OrderedRepeatsLocus
public import StackMHS.Boundary.OrderedBaseChange
public import StackMHS.Boundary.Branches
public import StackMHS.Betti.Point.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Geometric fibres of the ordered branch spaces

At a geometric point of the ambient scheme the labels are the lifts to
the scheme of branches. Over a field, the distinct-open condition means
that the lifts are pairwise different as maps of schemes. This uses the
open diagonal of the unramified map, and makes no assertion identifying
geometric lifts with their images in the original topological space.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace StackMHS.Boundary.OrderedStalk

open Ordered

variable {B X : Scheme.{u}} (ν : B ⟶ X) {Ω : Type u} [Field Ω] (x : Sp Ω ⟶ X)

/-- The geometric fibre of the map of branches. -/
abbrev labels := {b : Sp Ω ⟶ B // b ≫ ν = x}

/-- Equivalently these are sections of the base change to the field. -/
def labelSections :
    labels ν x ≃ {p : Sp Ω ⟶ pullback ν x // p ≫ pullback.snd ν x = 𝟙 _} where
  toFun b := ⟨pullback.lift b.val (𝟙 _) (b.property.trans (Category.id_comp _).symm),
    pullback.lift_snd ..⟩
  invFun p := ⟨p.val ≫ pullback.fst ν x, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.property, Category.id_comp]⟩
  left_inv b := Subtype.ext (pullback.lift_fst ..)
  right_inv p := by
    refine Subtype.ext (pullback.hom_ext (pullback.lift_fst ..) ?_)
    exact (pullback.lift_snd ..).trans p.property.symm

section Geometric

variable [IsAlgClosed Ω] [IsFinite ν]

/-- Over an algebraically closed field the labels correspond to the closed
points of the geometric fibre. -/
def labelClosedPoints : labels ν x ≃ closedPoints ↥(pullback ν x : Scheme.{u}) :=
  (labelSections ν x).trans (pointEquivClosedPoint (pullback.snd ν x))

theorem finite_labels : Finite (labels ν x) := by
  have h : (Set.univ : Set ↥(pullback ν x : Scheme.{u})).Finite := by
    simpa only [Set.preimage_univ] using (pullback.snd ν x).finite_preimage Set.finite_univ
  have := Set.finite_univ_iff.mp h
  exact Finite.of_injective _ (labelClosedPoints ν x).injective

theorem nonempty_labels_iff :
    Nonempty (labels ν x) ↔ x (IsLocalRing.closedPoint Ω) ∈ Set.range ν := by
  constructor
  · rintro ⟨b⟩
    let z : Sp Ω := IsLocalRing.closedPoint Ω
    exact ⟨b.val z, congrArg (fun f : Sp Ω ⟶ X => f z) b.property⟩
  · intro hx
    have hy : IsLocalRing.closedPoint Ω ∈ Set.range (pullback.snd ν x).base := by
      rw [range_base_of_isPullback (IsPullback.of_hasPullback ν x).flip]
      exact hx
    obtain ⟨y, _⟩ := hy
    have : JacobsonSpace ↥(pullback ν x : Scheme.{u}) :=
      LocallyOfFiniteType.jacobsonSpace (pullback.snd ν x)
    obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
      (show (Set.univ : Set ↥(pullback ν x : Scheme.{u})).Nonempty from ⟨y, Set.mem_univ _⟩)
      isOpen_univ.isLocallyClosed
    exact ⟨(labelClosedPoints ν x).symm ⟨z, hz⟩⟩

end Geometric

variable [IsSeparated ν] {m n : ℕ}

/-- The augmented diagram of geometric fibres of the actual distinct opens. -/
abbrev branches : Branches.{u} where
  Cell n := {a : Sp Ω ⟶ (distinctOpen ν n).toScheme // a ≫ point ν n = x}
  pull ι a := ⟨a.val ≫ select ν ι, by rw [Category.assoc, select_point, a.property]⟩
  pull_refl _ := Subtype.ext (by simp only [select_refl, Category.comp_id])
  pull_trans f g a := Subtype.ext (by simp only [Category.assoc, select_trans])

/-- A coordinate of a geometric point is a lift of the given base point. -/
def leg (a : (branches ν x).Cell n) (i : Fin n) : labels ν x :=
  ⟨a.val ≫ (distinctOpen ν n).ι ≫ fibrePowerLeg ν n i, by
    rw [Category.assoc, Category.assoc, fibrePowerLeg_comp]
    exact a.property⟩

theorem leg_injective (a : (branches ν x).Cell n) : Function.Injective (leg ν x a) := by
  intro i j h
  by_contra hij
  have he := congrArg Subtype.val h
  have hp : a.val ≫ (distinctOpen ν n).ι ≫ fibrePowerPair ν n i j =
      (leg ν x a i).val ≫ pullback.diagonal ν := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibrePowerPair, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
      rfl
    · simp only [Category.assoc, fibrePowerPair, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id]
      exact he.symm
  let z := IsLocalRing.closedPoint Ω
  apply (a.val z).property i j hij
  exact ⟨(leg ν x a i).val z, congrArg (fun f => f z) hp.symm⟩

/-- Distinct geometric tuples give embeddings of the label set. -/
def toEmbedding (a : (branches ν x).Cell n) : Fin n ↪ labels ν x :=
  ⟨leg ν x a, leg_injective ν x a⟩

theorem toEmbedding_injective (n : ℕ) :
    Function.Injective (toEmbedding ν x (n := n)) := by
  intro a b h
  apply Subtype.ext
  rw [← cancel_mono (distinctOpen ν n).ι]
  apply powerExt ν
  · rw [Category.assoc, Category.assoc]
    exact a.property.trans b.property.symm
  · intro i
    rw [Category.assoc, Category.assoc]
    exact congrArg Subtype.val (DFunLike.congr_fun h i)

theorem toEmbedding_pull (ι : Fin m ↪ Fin n) (a : (branches ν x).Cell n) :
    toEmbedding ν x ((branches ν x).pull ι a) = ι.trans (toEmbedding ν x a) := by
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  change (a.val ≫ select ν ι) ≫ (distinctOpen ν m).ι ≫ fibrePowerLeg ν m i =
    a.val ≫ (distinctOpen ν n).ι ≫ fibrePowerLeg ν n (ι i)
  rw [Category.assoc, select_ι_assoc, powerMap_leg]

variable [Unramified ν]

omit [IsSeparated ν] in
/-- Coincidence over the point of a field forces equality of the two
lifts, because the diagonal is open. -/
private theorem leg_eq_of_repeat (a : Sp Ω ⟶ fibrePower ν n) (i j : Fin n)
    (z : Sp Ω) (hz : a z ∈ repeatOpen ν i j) :
    a ≫ fibrePowerLeg ν n i = a ≫ fibrePowerLeg ν n j := by
  let U := repeatOpen ν i j
  have h : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    rwa [Subsingleton.elim w z]
  rw [← IsOpenImmersion.lift_fac U.ι a h, Category.assoc, Category.assoc]
  exact congrArg (IsOpenImmersion.lift U.ι a h ≫ ·) (repeatOpen_leg ν i j)

theorem toEmbedding_surjective (n : ℕ) :
    Function.Surjective (toEmbedding ν x (n := n)) := by
  intro e
  obtain ⟨a, h₀, hi⟩ := exists_tuple ν x (fun i => (e i).val) (fun i => (e i).property)
  have h : Set.range a ⊆ Set.range (distinctOpen ν n).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩ i j hij hz
    exact hij (e.injective (Subtype.ext <|
      (hi i).symm.trans ((leg_eq_of_repeat ν a i j z hz).trans (hi j))))
  let b := IsOpenImmersion.lift (distinctOpen ν n).ι a h
  have hb : b ≫ (distinctOpen ν n).ι = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨b, by rw [point, ← Category.assoc, hb, h₀]⟩, ?_⟩
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  change b ≫ (distinctOpen ν n).ι ≫ fibrePowerLeg ν n i = (e i).val
  rw [← Category.assoc, hb, hi]

/-- The ordered branch space over this point, including the empty tuple. -/
def embeddingEquiv (n : ℕ) : (branches ν x).Cell n ≃ (Fin n ↪ labels ν x) :=
  Equiv.ofBijective _ ⟨toEmbedding_injective ν x n, toEmbedding_surjective ν x n⟩

theorem embeddingEquiv_pull (ι : Fin m ↪ Fin n) (a : (branches ν x).Cell n) :
    embeddingEquiv ν x m ((branches ν x).pull ι a) =
      ι.trans (embeddingEquiv ν x n a) :=
  toEmbedding_pull ν x ι a

end StackMHS.Boundary.OrderedStalk
