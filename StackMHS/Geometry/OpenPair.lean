module

public import StackMHS.Geometry.ProperPair

/-!
# Nested open parts of proper pairs

An open embedding U → V can be represented by two proper pairs and
a morphism of closed pairs in the direction from the model of V to the
model of U. The preimage condition asserts that it induces exactly the
specified open immersion. The reduced complement of each smaller open
gives a canonical model in any proper ambient. These representatives
compose and can be refined to compare any two choices.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS.ProperPair

variable {S : Scheme.{0}} {U V W X : SFT S}

section Construct

variable (j : V ⟶ X) [IsOpenImmersion j.hom] [IsProper X.π]

def complementIdeal := vanishingIdeal (X := X.X)
  ⟨(Set.range j.hom)ᶜ, j.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩

/-- The pair of a proper scheme and the reduced complement of any open. -/
abbrev fromOpen : ProperPair V where
  ambient := X
  j := j
  boundary := { X := (complementIdeal j).subscheme
                π := (complementIdeal j).subschemeι ≫ X.π
                sft := {} }
  inclusion := ⟨(complementIdeal j).subschemeι, rfl⟩
  isClosed := (inferInstance : IsClosedImmersion (complementIdeal j).subschemeι)
  complement := (complementIdeal j).range_subschemeι.trans (coe_support_vanishingIdeal _)

variable (N : ProperPair U) (a : X ⟶ N.ambient)
    (h : a.hom ⁻¹' Set.range N.j.hom ⊆ Set.range j.hom)

include h in
theorem le_open_ker :
    N.inclusion.hom.ker ≤ ((fromOpen j).inclusion.hom ≫ a.hom).ker := by
  have he : (fromOpen j).inclusion.hom.ker = complementIdeal j :=
    (complementIdeal j).ker_subschemeι
  rw [Scheme.Hom.ker_comp, he, le_map_iff_comap_le, complementIdeal,
    ← le_support_iff_le_vanishingIdeal, support_comap]
  change (Set.range j.hom)ᶜ ⊆ a.hom ⁻¹' (N.inclusion.hom.ker.support : Set N.ambient.X)
  rw [Scheme.Hom.support_ker, N.inclusion.hom.isClosedEmbedding.isClosed_range.closure_eq,
    N.complement, Set.preimage_compl]
  exact Set.compl_subset_compl.mpr h

def openBoundary : (fromOpen j).boundary ⟶ N.boundary where
  hom := IsClosedImmersion.lift _ _ (le_open_ker j N a h)
  over := by
    rw [← N.inclusion.over, ← Category.assoc, IsClosedImmersion.lift_fac,
      Category.assoc, a.over]

theorem openBoundary_fac :
    openBoundary j N a h ≫ N.inclusion = (fromOpen j).inclusion ≫ a :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

def openMap : (fromOpen j).arrow ⟶ N.arrow :=
  Arrow.homMk (openBoundary j N a h) a (openBoundary_fac j N a h)

@[simp] theorem openMap_right : (openMap j N a h).right = a := rfl

end Construct

/-- The map of pairs above an open immersion identifies the prescribed
open of the first model with the full preimage of the second open. -/
structure Represents (u : U ⟶ V) {M : ProperPair V} {N : ProperPair U}
    (f : M.arrow ⟶ N.arrow) : Prop where
  comm : (u ≫ M.j) ≫ f.right = N.j
  preimage : f.right.hom ⁻¹' Set.range N.j.hom = Set.range (u ≫ M.j).hom

namespace Represents

variable {u : U ⟶ V} {v : V ⟶ W}
    {M : ProperPair W} {N : ProperPair V} {L : ProperPair U}
    {f : M.arrow ⟶ N.arrow} {g : N.arrow ⟶ L.arrow}

theorem preimage_restrict (hf : Represents v f) (u : U ⟶ V) :
    f.right.hom ⁻¹' Set.range (u ≫ N.j).hom = Set.range ((u ≫ v) ≫ M.j).hom := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have hx : x ∈ f.right.hom ⁻¹' Set.range N.j.hom := ⟨u.hom y, hy⟩
    rw [hf.preimage] at hx
    obtain ⟨z, rfl⟩ := hx
    have hz : N.j.hom (u.hom y) = N.j.hom z :=
      hy.trans (congrArg (fun k : V ⟶ N.ambient => k.hom z) hf.comm)
    have hu := N.j.hom.isOpenEmbedding.injective hz
    refine ⟨y, ?_⟩
    exact congrArg (v ≫ M.j).hom hu
  · rintro ⟨y, rfl⟩
    exact ⟨y, (congrArg (fun k : V ⟶ N.ambient => k.hom (u.hom y)) hf.comm).symm⟩

theorem comp (hf : Represents v f) (hg : Represents u g) : Represents (u ≫ v) (f ≫ g) where
  comm := by
    change _ ≫ f.right ≫ g.right = _
    rw [Category.assoc u v, ← Category.assoc, Category.assoc u, hf.comm, hg.comm]
  preimage := by
    change f.right.hom ⁻¹' (g.right.hom ⁻¹' Set.range L.j.hom) = _
    rw [hg.preimage, hf.preimage_restrict]

end Represents

section Restriction

variable (u : U ⟶ V) [IsOpenImmersion u.hom] (j : V ⟶ X)
    [IsOpenImmersion j.hom] [IsProper X.π]

scoped instance open_comp : IsOpenImmersion (u ≫ j).hom := by
  rw [SFT.comp_hom]
  infer_instance

omit [IsOpenImmersion u.hom] [IsOpenImmersion j.hom] [IsProper X.π] in
theorem range_comp : Set.range (u ≫ j).hom ⊆ Set.range j.hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨u.hom x, rfl⟩

/-- Nested opens in a single ambient give a canonical map of pairs. -/
def restriction : (fromOpen j).arrow ⟶ (fromOpen (u ≫ j)).arrow :=
  openMap j _ (𝟙 X) (range_comp u j)

@[simp] theorem restriction_right : (restriction u j).right = 𝟙 X := rfl

theorem represents_restriction : Represents u (restriction u j) where
  comm := Category.comp_id _
  preimage := rfl

end Restriction

open Compactification

theorem dense_preimage (M : ProperPair V) :
    M.embedding.hom ⁻¹' Set.range M.j.hom = Set.range M.dense.j.hom :=
  preimage_embed M.j

/-- A dense refinement represents the identity. -/
def fromDense {A : Compactification V} (M : ProperPair V) (a : A ⟶ M.dense) :
    (fromOpen A.j).arrow ⟶ M.arrow :=
  openMap A.j M (a.map ≫ M.embedding) (by
    change a.map.hom ⁻¹' (M.embedding.hom ⁻¹' Set.range M.j.hom) ⊆ _
    rw [M.dense_preimage, a.preimage_open])

theorem represents_fromDense {A : Compactification V} (M : ProperPair V) (a : A ⟶ M.dense) :
    Represents (𝟙 V) (fromDense M a) where
  comm := by
    change (𝟙 V ≫ A.j) ≫ a.map ≫ M.embedding = _
    rw [Category.id_comp, ← Category.assoc, a.comm, M.dense_embedding]
  preimage := by
    rw [Category.id_comp]
    change a.map.hom ⁻¹' (M.embedding.hom ⁻¹' Set.range M.j.hom) = _
    exact (congrArg (fun Z => a.map.hom ⁻¹' Z) M.dense_preimage).trans a.preimage_open

end StackMHS.ProperPair
