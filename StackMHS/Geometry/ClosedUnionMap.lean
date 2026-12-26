module

public import StackMHS.Geometry.Closure

/-!
# Morphisms of closures and closed unions

A commutative square of immersions in proper schemes extends to the
scheme-theoretic closures. A map respecting two closed subschemes
respects their union. Both statements use kernels of structure maps,
so they also apply to nonreduced schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS

variable {S : Scheme.{0}} {D E X Y Z T : SFT S}

namespace Geometry

theorem ker_le_of_square {a : D ⟶ X} {b : E ⟶ Y}
    {d : D ⟶ E} {f : X ⟶ Y} (w : a ≫ f = d ≫ b) :
    b.hom.ker ≤ (a.hom ≫ f.hom).ker := by
  rw [← SFT.comp_hom, w, SFT.comp_hom]
  exact d.hom.le_ker_comp _

namespace ClosedUnion

variable {a : D ⟶ X} {b : Z ⟶ X} {c : E ⟶ Y} {e : T ⟶ Y}
    (d : D ⟶ E) (g : Z ⟶ T) (f : X ⟶ Y)
    (w : a ≫ f = d ≫ c) (v : b ≫ f = g ≫ e)

include w v in
theorem map_ker : (inclusion c e).hom.ker ≤ ((inclusion a b).hom ≫ f.hom).ker := by
  rw [ker_inclusion, Scheme.Hom.ker_comp, ker_inclusion, le_map_iff_comap_le]
  have h₁ := ker_le_of_square w
  have h₂ := ker_le_of_square v
  rw [Scheme.Hom.ker_comp, le_map_iff_comap_le] at h₁ h₂
  exact le_inf ((comap_mono _ inf_le_left).trans h₁) ((comap_mono _ inf_le_right).trans h₂)

/-- A map carrying the two subschemes to the corresponding subschemes
also transports their scheme-theoretic union. -/
def map : obj a b ⟶ obj c e where
  hom := IsClosedImmersion.lift _ _ (map_ker d g f w v)
  over := by
    rw [← (inclusion c e).over, ← Category.assoc, IsClosedImmersion.lift_fac,
      Category.assoc, f.over, (inclusion a b).over]

@[reassoc] theorem map_inclusion : map d g f w v ≫ inclusion c e = inclusion a b ≫ f :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

@[reassoc] theorem left_map : left a b ≫ map d g f w v = d ≫ left c e := by
  apply SFT.Hom.ext
  apply (cancel_mono (inclusion c e).hom).mp
  rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc, map_inclusion,
    left_inclusion, left_inclusion_assoc, w]

@[reassoc] theorem right_map : right a b ≫ map d g f w v = g ≫ right c e := by
  apply SFT.Hom.ext
  apply (cancel_mono (inclusion c e).hom).mp
  rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc, map_inclusion,
    right_inclusion, right_inclusion_assoc, v]

end ClosedUnion
end Geometry

namespace Compactification

variable {a : Z ⟶ X} {b : T ⟶ Y} [IsImmersion a.hom] [IsImmersion b.hom]
    [IsProper X.π] [IsProper Y.π] (g : Z ⟶ T) (f : X ⟶ Y) (w : a ≫ f = g ≫ b)

include w in
theorem close_ker : (embed b).hom.ker ≤ ((embed a).hom ≫ f.hom).ker := by
  have he : (embed b).hom.ker = b.hom.ker := b.hom.ker.ker_subschemeι
  have he' : (embed a).hom.ker = a.hom.ker := a.hom.ker.ker_subschemeι
  have h := Geometry.ker_le_of_square w
  rw [Scheme.Hom.ker_comp] at h
  rw [he, Scheme.Hom.ker_comp, he']
  exact h

def closeMap : (close a).ambient ⟶ (close b).ambient where
  hom := IsClosedImmersion.lift _ _ (close_ker g f w)
  over := by
    rw [← (embed b).over, ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc,
      f.over, (embed a).over]

@[reassoc] theorem closeMap_embed : closeMap g f w ≫ embed b = embed a ≫ f :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

/-- The induced map of compactifications of the two locally closed parts. -/
def closeExtension : Extension (close a) (close b) g where
  map := closeMap g f w
  comm := by
    apply SFT.Hom.ext
    apply (cancel_mono (embed b).hom).mp
    rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc, closeMap_embed,
      close_embed_assoc, close_embed, w]

end Compactification
end StackMHS
