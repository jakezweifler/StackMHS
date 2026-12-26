module

public import StackMHS.Geometry.OpenPair

/-!
# A triple of proper schemes for localization

For X in a compactification A, write D for the boundary, and Z' for the
scheme-theoretic closure of a closed subscheme Z of X. The union E of D
and Z' is the complement of the open U = X ∖ Z in A. The triple D → E → A
represents the three compactly supported groups by proper excision.
Neither the closed subscheme nor its closure need be reduced.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace StackMHS.Compactification.Localization

open Geometry.ClosedUnion
open scoped ProperPair

variable {S : Scheme.{0}} {Z U X : SFT S}
    (A : Compactification X) (z : Z ⟶ X) [IsClosedImmersion z.hom]

scoped instance immersion : IsImmersion (z ≫ A.j).hom := by
  rw [SFT.comp_hom]
  infer_instance

/-- The closure of the closed part inside the ambient proper scheme. -/
abbrev closedModel := close (z ≫ A.j)

def extension : Extension (closedModel A z) A z :=
  ⟨embed (z ≫ A.j), close_embed _⟩

instance : IsClosedImmersion (extension A z).map.hom :=
  (inferInstance : IsClosedImmersion (embed (z ≫ A.j)).hom)

/-- A point in X is in the closure of Z exactly when it lies in Z. -/
theorem mem_extension (x : X.X) :
    A.j.hom x ∈ Set.range (extension A z).map.hom ↔ x ∈ Set.range z.hom := by
  constructor
  · rintro ⟨y, e⟩
    have hy : y ∈ (extension A z).map.hom ⁻¹' Set.range A.j.hom := ⟨x, e.symm⟩
    rw [(extension A z).preimage_open] at hy
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, A.j.hom.isOpenEmbedding.injective
      ((congrArg (fun k : Z ⟶ A.ambient => k.hom a) (extension A z).comm).symm.trans e)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(closedModel A z).j.hom a,
      congrArg (fun k : Z ⟶ A.ambient => k.hom a) (extension A z).comm⟩

abbrev union := obj A.inclusion (extension A z).map
abbrev inner : A.boundary ⟶ union A z := left _ _
abbrev outer : union A z ⟶ A.ambient := Geometry.ClosedUnion.inclusion _ _
abbrev side : (closedModel A z).ambient ⟶ union A z := right _ _

@[reassoc] theorem triangle : inner A z ≫ outer A z = A.inclusion :=
  left_inclusion _ _

@[reassoc] theorem side_outer : side A z ≫ outer A z = (extension A z).map :=
  right_inclusion _ _

theorem square : (extension A z).boundaryMap ≫ inner A z =
    (closedModel A z).inclusion ≫ side A z := by
  apply SFT.Hom.ext
  apply (cancel_mono (outer A z).hom).mp
  rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc, triangle,
    side_outer, Extension.boundary_comm]

theorem preimage_side :
    (side A z).hom ⁻¹' Set.range (inner A z).hom ⊆
      Set.range (closedModel A z).inclusion.hom := by
  rw [← (extension A z).preimage_boundary, ← side_outer]
  rintro _ ⟨x, hx⟩
  exact ⟨x, (congrArg (fun k : A.boundary ⟶ A.ambient => k.hom x)
    (triangle A z)).symm.trans (congrArg (outer A z).hom hx)⟩

def excisionMap : Arrow.mk (closedModel A z).inclusion ⟶ Arrow.mk (inner A z) :=
  Arrow.homMk (extension A z).boundaryMap (side A z) (square A z)

def secondMap : Arrow.mk (inner A z) ⟶ A.pair.arrow :=
  Arrow.homMk (𝟙 A.boundary) (outer A z) ((Category.id_comp _).trans (triangle A z).symm)

theorem excision_second : excisionMap A z ≫ secondMap A z = (extension A z).pair :=
  Extension.pair_ext (side_outer A z)

variable (u : U ⟶ X) [IsOpenImmersion u.hom] (h : Set.range z.hom = (Set.range u.hom)ᶜ)

include h in
omit [IsOpenImmersion u.hom] in
theorem complement : Set.range (outer A z).hom = (Set.range (u ≫ A.j).hom)ᶜ := by
  rw [Geometry.ClosedUnion.range_inclusion, A.range_inclusion]
  ext y
  by_cases hy : y ∈ Set.range A.j.hom
  · obtain ⟨x, rfl⟩ := hy
    have hx : A.j.hom x ∈ Set.range A.j.hom := ⟨x, rfl⟩
    have hu : A.j.hom x ∈ Set.range (u ≫ A.j).hom ↔ x ∈ Set.range u.hom := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, A.j.hom.isOpenEmbedding.injective ha⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    simp only [Set.mem_union, Set.mem_compl_iff, hx, not_true, false_or, mem_extension, h, hu]
  · exact iff_of_true (Or.inl hy) (fun e => hy (ProperPair.range_comp _ _ e))

/-- The boundary enlarged by the closed part gives a proper pair for U. -/
def openModel : ProperPair U where
  ambient := A.ambient
  j := u ≫ A.j
  boundary := union A z
  inclusion := outer A z
  complement := complement A z u h

def firstMap : A.pair.arrow ⟶ (openModel A z u h).arrow :=
  Arrow.homMk (inner A z) (𝟙 A.ambient) ((triangle A z).trans (Category.comp_id _).symm)

theorem represents_first : ProperPair.Represents u (firstMap A z u h) where
  comm := Category.comp_id _
  preimage := rfl

end StackMHS.Compactification.Localization
