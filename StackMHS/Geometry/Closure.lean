module

public import StackMHS.Geometry.ClosedUnion

/-!
# Closing immersions in proper models

The scheme-theoretic image of a locally closed subscheme of a proper
scheme is a compactification. Its reduced boundary maps to any prescribed
closed subscheme which contains that boundary on supports. In particular
we can compute H_c by an open immersion which is not dense.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS.Compactification

variable {S : Scheme.{0}} {U Y D : SFT S} (j : U ⟶ Y) [IsProper Y.π] [IsImmersion j.hom]

/-- Compactify an immersion by its scheme-theoretic image. -/
def close : Compactification U where
  ambient := { X := j.hom.image, π := j.hom.imageι ≫ Y.π, sft := {} }
  proper := (inferInstance : IsProper (j.hom.imageι ≫ Y.π))
  j := ⟨j.hom.toImage, by
    change j.hom.toImage ≫ j.hom.imageι ≫ Y.π = _
    rw [← Category.assoc, j.hom.toImage_imageι, j.over]⟩
  isOpen := (inferInstance : IsOpenImmersion j.hom.toImage)
  dense := Geometry.dominant_toImage j.hom

def embed : (close j).ambient ⟶ Y := ⟨j.hom.imageι, rfl⟩

instance : IsClosedImmersion (embed j).hom :=
  (inferInstance : IsClosedImmersion j.hom.imageι)

@[reassoc (attr := simp)] theorem close_embed : (close j).j ≫ embed j = j :=
  SFT.Hom.ext j.hom.toImage_imageι

theorem range_le_embed : Set.range j.hom ⊆ Set.range (embed j).hom := by
  rintro _ ⟨x, rfl⟩
  have e := congrArg (fun f : U ⟶ Y => f.hom x) (close_embed j)
  exact ⟨(close j).j.hom x, e⟩

theorem preimage_embed :
    (embed j).hom ⁻¹' Set.range j.hom = Set.range (close j).j.hom := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, (embed j).hom.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : U ⟶ Y => f.hom u) (close_embed j)).trans hu
  · rintro ⟨u, rfl⟩
    exact ⟨u, (congrArg (fun f : U ⟶ Y => f.hom u) (close_embed j)).symm⟩

variable {V : SFT S} (A : Compactification U) (a : A.ambient ⟶ V)
    (d : D ⟶ V) [IsClosedImmersion d.hom]
    (h : Set.range A.inclusion.hom ⊆ a.hom ⁻¹' Set.range d.hom)

include h in
theorem boundary_le_ker : d.hom.ker ≤ (A.inclusion.hom ≫ a.hom).ker := by
  rw [Scheme.Hom.ker_comp, A.ker_inclusion, le_map_iff_comap_le]
  change _ ≤ vanishingIdeal A.closed
  rw [← le_support_iff_le_vanishingIdeal, support_comap]
  change (Set.range A.j.hom)ᶜ ⊆ a.hom ⁻¹' (d.hom.ker.support : Set V.X)
  rw [← A.range_inclusion, Scheme.Hom.support_ker, d.hom.isClosedEmbedding.isClosed_range.closure_eq]
  exact h

/-- Factor the map of the reduced complement through any closed subscheme
that contains its image. -/
def boundaryLift : A.boundary ⟶ D where
  hom := IsClosedImmersion.lift _ _ (boundary_le_ker A a d h)
  over := by
    rw [← d.over, ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc,
      a.over, A.inclusion.over]

@[reassoc (attr := simp)] theorem boundaryLift_fac :
    boundaryLift A a d h ≫ d = A.inclusion ≫ a :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

section Open

variable (b : D ⟶ Y) [IsClosedImmersion b.hom]
    (hb : Set.range b.hom = (Set.range j.hom)ᶜ)
include hb

omit [IsClosedImmersion b.hom] in
theorem preimage_complement :
    (embed j).hom ⁻¹' Set.range b.hom = Set.range (close j).inclusion.hom := by
  rw [hb, Set.preimage_compl, preimage_embed, range_inclusion]

theorem closed_excision : IsProperExcision b.hom (embed j).hom := by
  apply Geometry.excision_of_closed_cover
  rw [hb, compl_compl]
  exact range_le_embed j

end Open

end StackMHS.Compactification
