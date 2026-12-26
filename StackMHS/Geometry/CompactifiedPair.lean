module

public import StackMHS.Geometry.Compactified
public import StackMHS.Geometry.Deep.ProjectiveLine.Induction
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StackMHS.Betti.An.Eval

/-!
# The closed boundary of a compactification

We use the vanishing ideal of the closed complement. Every morphism
between compactifications is an isomorphism over the given open part.
It induces a morphism of closed complements and a proper excision square.
The boundary is taken with its reduced structure, so the square of
closed immersions need only agree with a pullback on supports.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS.Compactification

variable {S : Scheme.{0}} {U : SFT S}

section Boundary

variable (A : Compactification U)

/-- The closed complement as a set. -/
def closed : TopologicalSpace.Closeds A.ambient.X :=
  ⟨(Set.range A.j.hom)ᶜ, A.j.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩

def ideal := vanishingIdeal A.closed

def boundary : SFT S where
  X := A.ideal.subscheme
  π := A.ideal.subschemeι ≫ A.ambient.π
  sft := {}

def inclusion : A.boundary ⟶ A.ambient := ⟨A.ideal.subschemeι, rfl⟩

instance : IsClosedImmersion A.inclusion.hom :=
  (inferInstance : IsClosedImmersion A.ideal.subschemeι)

instance : IsProper A.boundary.π :=
  (inferInstance : IsProper (A.ideal.subschemeι ≫ A.ambient.π))

theorem range_inclusion : Set.range A.inclusion.hom = (Set.range A.j.hom)ᶜ :=
  A.ideal.range_subschemeι.trans (coe_support_vanishingIdeal A.closed)

theorem ker_inclusion : A.inclusion.hom.ker = A.ideal := A.ideal.ker_subschemeι

end Boundary

namespace Extension

variable {V W : SFT S} {A : Compactification U} {B : Compactification V}
    {C : Compactification W} {g : U ⟶ V} {k : V ⟶ W} (f : Extension A B g)

theorem over_open : A.j.hom ≫ f.map.hom = g.hom ≫ B.j.hom :=
  congrArg (fun t : U ⟶ B.ambient => t.hom) f.comm

variable [IsProper g.hom]

/-- Properness of the map on open parts ensures that no boundary point
maps into the open. The open part is a proper immersion into the pullback
and is schematically dense there by open base change. -/
theorem cartesian_open : IsPullback A.j.hom g.hom f.map.hom B.j.hom := by
  let a := pullback.fst f.map.hom B.j.hom
  let b := pullback.snd f.map.hom B.j.hom
  let h := f.over_open
  let l := pullback.lift _ _ h
  have h₁ : l ≫ a = A.j.hom := pullback.lift_fst ..
  have h₂ : l ≫ b = g.hom := pullback.lift_snd ..
  have hc : IsProper (l ≫ b) := by rw [h₂]; infer_instance
  have hp : IsProper l := IsProper.of_comp l b
  have ho : IsImmersion (l ≫ a) := by rw [h₁]; infer_instance
  have hi : IsImmersion l := IsImmersion.of_comp l a
  have hf : IsClosedImmersion l := .of_isPreimmersion l l.isClosedMap.isClosed_range
  have sq : IsPullback (𝟙 U.X) l A.j.hom a :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, h₁]⟩
  have hd := IsSchemeTheoreticallyDominant.of_isPullback sq
  have hl : IsIso l := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr l.ker_eq_bot
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso l) h₁ h₂

theorem preimage_open :
    f.map.hom ⁻¹' Set.range B.j.hom = Set.range A.j.hom := by
  let e := f.cartesian_open.isoPullback
  rw [← Scheme.Pullback.range_fst, ← f.cartesian_open.isoPullback_hom_fst,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ]

theorem preimage_boundary :
    f.map.hom ⁻¹' Set.range B.inclusion.hom = Set.range A.inclusion.hom := by
  rw [range_inclusion, range_inclusion, Set.preimage_compl, f.preimage_open]

theorem boundary_ker :
    B.inclusion.hom.ker ≤ (A.inclusion.hom ≫ f.map.hom).ker := by
  rw [Scheme.Hom.ker_comp, ker_inclusion, ker_inclusion, le_map_iff_comap_le]
  change B.ideal.comap f.map.hom ≤ vanishingIdeal A.closed
  rw [← le_support_iff_le_vanishingIdeal, support_comap]
  change (Set.range A.j.hom)ᶜ ⊆ f.map.hom ⁻¹' (B.ideal.support : Set B.ambient.X)
  rw [← B.ideal.range_subschemeι]
  change _ ⊆ f.map.hom ⁻¹' Set.range B.inclusion.hom
  rw [f.preimage_boundary, range_inclusion]

/-- The map on boundaries is forced by the map on ambient spaces. -/
def boundaryMap : A.boundary ⟶ B.boundary where
  hom := IsClosedImmersion.lift _ _ f.boundary_ker
  over := by
    rw [← B.inclusion.over, ← Category.assoc, IsClosedImmersion.lift_fac,
      Category.assoc, f.map.over, A.inclusion.over]

@[reassoc (attr := simp)] theorem boundary_comm :
    f.boundaryMap ≫ B.inclusion = A.inclusion ≫ f.map :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ f.boundary_ker)

def pair : Arrow.mk A.inclusion ⟶ Arrow.mk B.inclusion :=
  Arrow.homMk f.boundaryMap f.map f.boundary_comm

@[simp] theorem pair_right : f.pair.right = f.map := rfl

@[simp] theorem pair_left : f.pair.left = f.boundaryMap := rfl

theorem pair_ext {u v : Arrow.mk A.inclusion ⟶ Arrow.mk B.inclusion}
    (e : u.right = v.right) : u = v := by
  ext1
  · apply SFT.Hom.ext
    apply (cancel_mono B.inclusion.hom).mp
    rw [← SFT.comp_hom, ← SFT.comp_hom]
    have hu := Arrow.w u
    have hv := Arrow.w v
    rw [e] at hu
    exact congrArg SFT.Hom.hom (hu.trans hv.symm)
  · exact e

scoped instance proper_comp [IsProper k.hom] : IsProper (g ≫ k).hom := by
  rw [SFT.comp_hom]
  infer_instance

theorem pair_comp [IsProper k.hom] (r : Extension B C k) :
    (f.comp r).pair = f.pair ≫ r.pair := pair_ext rfl

end Extension

namespace Hom

variable {A B C : Compactification U} (f : A ⟶ B)

theorem over_open : A.j.hom ≫ f.map.hom = B.j.hom :=
  congrArg (fun t : U ⟶ B.ambient => t.hom) f.comm

theorem cartesian_open : IsPullback A.j.hom (𝟙 U.X) f.map.hom B.j.hom :=
  f.extension.cartesian_open

theorem preimage_open :
    f.map.hom ⁻¹' Set.range B.j.hom = Set.range A.j.hom :=
  f.extension.preimage_open

theorem preimage_boundary :
    f.map.hom ⁻¹' Set.range B.inclusion.hom = Set.range A.inclusion.hom :=
  f.extension.preimage_boundary

theorem boundary_ker :
    B.inclusion.hom.ker ≤ (A.inclusion.hom ≫ f.map.hom).ker :=
  f.extension.boundary_ker

def boundaryMap : A.boundary ⟶ B.boundary := f.extension.boundaryMap

@[reassoc (attr := simp)] theorem boundary_comm :
    f.boundaryMap ≫ B.inclusion = A.inclusion ≫ f.map :=
  f.extension.boundary_comm

@[simp] theorem boundaryMap_id (A : Compactification U) :
    (𝟙 A : A ⟶ A).boundaryMap = 𝟙 _ := by
  apply SFT.Hom.ext
  apply (cancel_mono A.inclusion.hom).mp
  rw [← SFT.comp_hom, boundary_comm, id_map, Category.comp_id, SFT.id_hom, Category.id_comp]

@[simp] theorem boundaryMap_comp (g : B ⟶ C) :
    (f ≫ g).boundaryMap = f.boundaryMap ≫ g.boundaryMap := by
  apply SFT.Hom.ext
  apply (cancel_mono C.inclusion.hom).mp
  simp only [← SFT.comp_hom, Category.assoc, boundary_comm, boundary_comm_assoc, comp_map]

/-- Over every field, points outside the closed complement lift uniquely. -/
theorem properExcision : IsProperExcision B.inclusion.hom f.map.hom where
  closed := inferInstance
  proper := inferInstance
  lifts := by
    intro L inst x hx
    rw [B.inclusion.hom.range_pt_support, Set.mem_preimage, B.range_inclusion,
      Set.mem_compl_iff, not_not] at hx
    obtain ⟨z,rfl⟩ : x ∈ Set.range B.j.hom.pt := by
      rw [B.j.hom.range_pt_support]
      exact hx
    refine ⟨A.j.hom.pt z, ?_, ?_⟩
    · change f.map.hom.pt (A.j.hom.pt z) = B.j.hom.pt z
      rw [← Scheme.pt.pt_comp, f.over_open]
    · intro y hy
      have h : y.hom ≫ f.map.hom = z.hom ≫ B.j.hom := congrArg Scheme.pt.hom hy
      let l := f.cartesian_open.lift y.hom z.hom h
      have hl : l = z.hom := (Category.comp_id l).symm.trans (f.cartesian_open.lift_snd _ _ _)
      apply Scheme.pt.ext
      exact (f.cartesian_open.lift_fst _ _ h).symm.trans (congrArg (· ≫ A.j.hom) hl)

end Hom

def pairFunctor (U : SFT S) : Compactification U ⥤ Arrow (SFT S) where
  obj A := Arrow.mk A.inclusion
  map f := Arrow.homMk f.boundaryMap f.map f.boundary_comm
  map_id _ := by ext1 <;> simp
  map_comp _ _ := by ext1 <;> simp

end StackMHS.Compactification
