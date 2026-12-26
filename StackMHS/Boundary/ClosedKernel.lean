module

public import StackMHS.Boundary.CartKernel
public import StackMHS.Boundary.ClosedCover
public import StackMHS.Boundary.ClosedVanishing

/-!
# Acyclicity of the binary restriction kernel

Apply proper excision to a pair of closed immersions. Extension by zero
on singular simplices yields degreewise gluing, without assuming that the
closed pieces admit continuous local sections or have covering interiors.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary

open ClosedCover

namespace BinaryClosedCover

variable {S : Scheme.{0}} {Z : SFT S} (C : BinaryClosedCover Z) (s : S.pt ℂ)
  {A : Type} [AddCommGroup A] {i j : ℤ}

/-- The inverse image of the right support on the left is the support of
the overlap. Only the reverse inclusion was specified in the cover data. -/
theorem preimage_left : C.leftIn.hom ⁻¹' Set.range C.rightIn.hom = Set.range C.toLeft.hom := by
  have hc (z : C.overlap.X) : C.leftIn.hom (C.toLeft.hom z) =
      C.rightIn.hom (C.toRight.hom z) := by
    change (C.toLeft ≫ C.leftIn).hom z = (C.toRight ≫ C.rightIn).hom z
    rw [C.comm]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := C.preimage (show y ∈ C.rightIn.hom ⁻¹' Set.range C.leftIn.hom
      from ⟨x, hy.symm⟩)
    refine ⟨z, C.leftIn.hom.isClosedEmbedding.injective ?_⟩
    rw [hc, hz, hy]
  · rintro ⟨z, rfl⟩
    exact ⟨C.toRight.hom z, (hc z).symm⟩

theorem preimage_right :
    C.rightIn.hom ⁻¹' Set.range C.leftIn.hom = Set.range C.toRight.hom := by
  refine Set.Subset.antisymm C.preimage ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨C.toLeft.hom z, ?_⟩
  change (C.toLeft ≫ C.leftIn).hom z = (C.toRight ≫ C.rightIn).hom z
  rw [C.comm]

/-- A cochain on the left vanishing on the overlap extends to a cochain
on Z vanishing on the right. -/
theorem extend_left (x : (complex s A C.left).E i) (h : (res s A C.toLeft).f i x = 0) :
    ∃ z : (complex s A Z).E i, (res s A C.leftIn).f i z = x ∧
      (res s A C.rightIn).f i z = 0 := by
  obtain ⟨z, hz, hvan⟩ := extend C.leftIn x
  refine ⟨z, hz, (res_zero_iff C.rightIn).mpr (hvan _ ?_)⟩
  rw [C.preimage_left]
  exact (res_zero_iff C.toLeft).mp h

/-- Degreewise gluing of a compatible pair of singular cochains. -/
theorem glue (x : (complex s A C.left).E i) (y : (complex s A C.right).E i)
    (h : (res s A C.toLeft).f i x = (res s A C.toRight).f i y) :
    ∃ z : (complex s A Z).E i, (res s A C.leftIn).f i z = x ∧
      (res s A C.rightIn).f i z = y := by
  obtain ⟨a, ha⟩ := pull_surjective (C.rightIn.an s) (C.rightIn.isEmbedding_pt s).injective y
  have hc : (res s A C.toLeft).comp (res s A C.leftIn) =
      (res s A C.toRight).comp (res s A C.rightIn) := by
    rw [res, res, res, res, ← pull_comp, ← pull_comp, SFT.an_comm s C.comm]
  have hv : (res s A C.toLeft).f i (x - (res s A C.leftIn).f i a) = 0 := by
    rw [map_sub, h, ← ha, sub_eq_zero]
    exact (congrArg (fun f => f.f i a) hc).symm
  obtain ⟨b, hb, hb'⟩ := C.extend_left s _ hv
  refine ⟨b + a, ?_, ?_⟩
  · rw [map_add, hb, sub_add_cancel]
  · rw [map_add, hb', zero_add]
    exact ha

/-- The simultaneous restriction kernel is acyclic. -/
theorem joint_primitive [BettiExcision] (e : i + 1 = j) (x : (complex s A Z).E j)
    (hx : (complex s A Z).Cycle x) (hl : (res s A C.leftIn).f j x = 0)
    (hr : (res s A C.rightIn).f j x = 0) :
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧
      (res s A C.leftIn).f i y = 0 ∧ (res s A C.rightIn).f i y = 0 :=
  CartKernel.primitive
    (BettiExcision.proper s A C.leftIn C.rightIn C.toLeft C.toRight
      C.properExcision C.comm C.preimage)
    (fun _ => pull_surjective _ (C.toLeft.isEmbedding_pt s).injective)
    (fun _ => C.glue s) e x hx hl hr

end BinaryClosedCover

end StackMHS.Boundary
