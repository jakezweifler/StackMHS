/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/Rdim.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Deep.ProjectiveLine.Smooth
public import StackMHS.Geometry.Proj.Relative
public import StackMHS.Geometry.Smooth.Defs
import StackMHS.Geometry.Smooth.Rdim
import StackMHS.Geometry.Smooth.Affine

/-! # Relative dimension of projective space -/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {ι : Type} [Finite ι] {S : Scheme.{0}}

namespace PSpace

instance : Smooth (rel ι S).π :=
  inferInstanceAs (Smooth (prod.fst : S ⨯ PSpace ι ⟶ S))

lemma rdim_fst (x : ↥(S ⨯ PSpace ι)) :
    (prod.fst : S ⨯ PSpace ι ⟶ S).rdim x = Nat.card ι - 1 := by
  obtain ⟨i, hi⟩ := exists_mem_relChart S x
  rw [← opensRange_ofAffine] at hi
  obtain ⟨y, rfl⟩ := hi
  have h := Scheme.Hom.rdim_comp (ofAffine S i) prod.fst y
  rw [ofAffine_fst, (AffineSpace.chart y).rdim, Scheme.Hom.rdim_of_etale, zero_add] at h
  rw [← h]
  classical
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = i)]
  simp

lemma rdim_rel (x : (rel ι S).X) :
    (rel ι S).π.rdim x = Nat.card ι - 1 :=
  rdim_fst x

end PSpace

namespace ProjectiveLine

lemma rdim_π (x : ProjectiveLine S) : (π S).rdim x = 1 := by
  rw [π, PSpace.rdim_fst, Nat.card_fin]

end ProjectiveLine

end AlgebraicGeometry
