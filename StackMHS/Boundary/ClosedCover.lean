module

public import StackMHS.Betti.Singular.Excision
public import StackMHS.Betti.An.Eval
public import StackMHS.Betti.Point.Sub
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Binary closed covers over an arbitrary base

Two closed subschemes covering the ambient scheme form a proper excision
square with their intersection. The condition on the overlap concerns
only the support, as expected for singular cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS.Boundary

/-- Two closed subschemes and a closed overlap with the specified supports.
The scheme structure of the overlap need not be the pullback structure. -/
structure BinaryClosedCover {S : Scheme.{0}} (Z : SFT S) where
  left : SFT S
  right : SFT S
  overlap : SFT S
  leftIn : left ⟶ Z
  rightIn : right ⟶ Z
  toLeft : overlap ⟶ left
  toRight : overlap ⟶ right
  [closedLeft : IsClosedImmersion leftIn.hom]
  [closedRight : IsClosedImmersion rightIn.hom]
  [closedToLeft : IsClosedImmersion toLeft.hom]
  [closedToRight : IsClosedImmersion toRight.hom]
  comm : toLeft ≫ leftIn = toRight ≫ rightIn
  cover : Set.range leftIn.hom ∪ Set.range rightIn.hom = Set.univ
  preimage : rightIn.hom ⁻¹' Set.range leftIn.hom ⊆ Set.range toRight.hom

attribute [instance] BinaryClosedCover.closedLeft BinaryClosedCover.closedRight
  BinaryClosedCover.closedToLeft BinaryClosedCover.closedToRight

namespace BinaryClosedCover

variable {S : Scheme.{0}} {Z : SFT S} (C : BinaryClosedCover Z)

/-- Outside the left part, the right inclusion is bijective on points
over every field. -/
theorem properExcision : IsProperExcision C.leftIn.hom C.rightIn.hom where
  closed := inferInstance
  proper := inferInstance
  lifts := by
    intro L inst x hx
    rw [C.leftIn.hom.range_pt_support, Set.mem_preimage] at hx
    have h : x.support ∈ Set.range C.leftIn.hom ∪ Set.range C.rightIn.hom :=
      C.cover.symm ▸ Set.mem_univ _
    obtain ⟨y, hy⟩ : x ∈ Set.range C.rightIn.hom.pt := by
      rw [C.rightIn.hom.range_pt_support]
      exact h.resolve_left hx
    exact ⟨y, hy, fun y' hy' => C.rightIn.hom.pt_injective (hy'.trans hy.symm)⟩


/-- The closed cover associated with a pair of ideals. Its overlap is the
scheme-theoretic intersection. -/
def ofIdeals (Z : SFT S) (I J : Z.X.IdealSheafData)
    (h : (I.support : Set Z.X) ∪ (J.support : Set Z.X) = Set.univ) :
    BinaryClosedCover Z where
  left := Z.closedSub I
  right := Z.closedSub J
  overlap := (Z.closedSub J).closedSub (I.comap (Z.closedImm J).hom)
  leftIn := Z.closedImm I
  rightIn := Z.closedImm J
  toLeft := (Z.closedImm J).closedSub _ I le_rfl
  toRight := (Z.closedSub J).closedImm _
  closedToLeft := by
    exact MorphismProperty.of_isPullback ((Z.closedImm J).isPullback_closedSub I).flip
      (P := @IsClosedImmersion) inferInstance
  comm := SFT.Hom.closedSub_imm _ _ _ _
  cover := by
    rw [SFT.closedImm_hom, SFT.closedImm_hom, range_subschemeι, range_subschemeι]
    exact h
  preimage := by
    change (Z.closedImm J).hom ⁻¹' Set.range I.subschemeι ⊆
      Set.range (I.comap (Z.closedImm J).hom).subschemeι
    rw [range_subschemeι, range_subschemeι, support_comap]
    exact Set.Subset.rfl

/-- The cover attached to two closed supports, using their reduced structures. -/
def ofClosed (Z : SFT S) (U V : TopologicalSpace.Closeds Z.X)
    (h : (U : Set Z.X) ∪ (V : Set Z.X) = Set.univ) : BinaryClosedCover Z :=
  ofIdeals Z (vanishingIdeal U) (vanishingIdeal V)
    (by rw [coe_support_vanishingIdeal, coe_support_vanishingIdeal]; exact h)

theorem ofClosed_left (Z : SFT S) (U V : TopologicalSpace.Closeds Z.X)
    (h : (U : Set Z.X) ∪ (V : Set Z.X) = Set.univ) :
    Set.range (ofClosed Z U V h).leftIn.hom = U :=
  (vanishingIdeal U).range_subschemeι.trans (coe_support_vanishingIdeal U)

theorem ofClosed_right (Z : SFT S) (U V : TopologicalSpace.Closeds Z.X)
    (h : (U : Set Z.X) ∪ (V : Set Z.X) = Set.univ) :
    Set.range (ofClosed Z U V h).rightIn.hom = V :=
  (vanishingIdeal V).range_subschemeι.trans (coe_support_vanishingIdeal V)

end BinaryClosedCover

end StackMHS.Boundary
