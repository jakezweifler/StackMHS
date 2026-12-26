module

public import StackMHS.Geometry.CompactifiedPair
import StackMHS.Betti.An.Eval

/-!
# Scheme-theoretic union of two closed subschemes

Take the intersection of the two ideals. The associated closed subset
is the union because the product and intersection have the same radical.
This construction keeps the given scheme structures and both inclusions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS.Geometry

variable {S : Scheme.{0}} {D Z X : SFT S}

theorem support_inf {Y : Scheme.{0}} (I J : Y.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  rw [← support_radical, radical_inf, ← radical_mul, support_radical, support_mul]

/-- A pair of closed immersions covering the ambient set gives proper
excision over every field. -/
theorem excision_of_closed_cover (a : D ⟶ X) (b : Z ⟶ X)
    [IsClosedImmersion a.hom] [IsClosedImmersion b.hom]
    (h : (Set.range a.hom)ᶜ ⊆ Set.range b.hom) : IsProperExcision a.hom b.hom where
  closed := inferInstance
  proper := inferInstance
  lifts := by
    intro L inst x hx
    rw [a.hom.range_pt_support, Set.mem_preimage] at hx
    obtain ⟨z, hz⟩ : x ∈ Set.range b.hom.pt := by
      rw [b.hom.range_pt_support]
      exact h hx
    exact ⟨z, hz, fun y hy => b.hom.pt_injective (hy.trans hz.symm)⟩

namespace ClosedUnion

variable (a : D ⟶ X) (b : Z ⟶ X)

def ideal := a.hom.ker ⊓ b.hom.ker

def obj : SFT S where
  X := (ideal a b).subscheme
  π := (ideal a b).subschemeι ≫ X.π
  sft := {}

def inclusion : obj a b ⟶ X := ⟨(ideal a b).subschemeι, rfl⟩

instance : IsClosedImmersion (inclusion a b).hom :=
  (inferInstance : IsClosedImmersion (ideal a b).subschemeι)

instance [IsProper X.π] : IsProper (obj a b).π :=
  (inferInstance : IsProper ((ideal a b).subschemeι ≫ X.π))

theorem ker_inclusion : (inclusion a b).hom.ker = ideal a b :=
  (ideal a b).ker_subschemeι

theorem range_inclusion [IsClosedImmersion a.hom] [IsClosedImmersion b.hom] :
    Set.range (inclusion a b).hom = Set.range a.hom ∪ Set.range b.hom := by
  rw [show Set.range (inclusion a b).hom = _ from (ideal a b).range_subschemeι,
    ideal, support_inf, TopologicalSpace.Closeds.coe_sup, Scheme.Hom.support_ker,
    Scheme.Hom.support_ker, a.hom.isClosedEmbedding.isClosed_range.closure_eq,
    b.hom.isClosedEmbedding.isClosed_range.closure_eq]

def left : D ⟶ obj a b where
  hom := IsClosedImmersion.lift (inclusion a b).hom a.hom
    ((ker_inclusion a b).le.trans inf_le_left)
  over := by rw [← (inclusion a b).over, ← Category.assoc, IsClosedImmersion.lift_fac, a.over]

def right : Z ⟶ obj a b where
  hom := IsClosedImmersion.lift (inclusion a b).hom b.hom
    ((ker_inclusion a b).le.trans inf_le_right)
  over := by rw [← (inclusion a b).over, ← Category.assoc, IsClosedImmersion.lift_fac, b.over]

@[reassoc (attr := simp)] theorem left_inclusion : left a b ≫ inclusion a b = a :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

@[reassoc (attr := simp)] theorem right_inclusion : right a b ≫ inclusion a b = b :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

instance [IsClosedImmersion a.hom] : IsClosedImmersion (left a b).hom := by
  have : IsClosedImmersion ((left a b).hom ≫ (inclusion a b).hom) := by
    rw [← SFT.comp_hom, left_inclusion]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (inclusion a b).hom

instance [IsClosedImmersion b.hom] : IsClosedImmersion (right a b).hom := by
  have : IsClosedImmersion ((right a b).hom ≫ (inclusion a b).hom) := by
    rw [← SFT.comp_hom, right_inclusion]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (inclusion a b).hom

theorem cover [IsClosedImmersion a.hom] [IsClosedImmersion b.hom] :
    Set.range (left a b).hom ∪ Set.range (right a b).hom = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have h : (inclusion a b).hom x ∈ Set.range a.hom ∪ Set.range b.hom := by
    rw [← range_inclusion]
    exact ⟨x, rfl⟩
  rcases h with ⟨y, hy⟩ | ⟨z, hz⟩
  · refine Or.inl ⟨y, (inclusion a b).hom.isClosedEmbedding.injective ?_⟩
    change ((left a b).hom ≫ (inclusion a b).hom) y = _
    rwa [← SFT.comp_hom, left_inclusion]
  · refine Or.inr ⟨z, (inclusion a b).hom.isClosedEmbedding.injective ?_⟩
    change ((right a b).hom ≫ (inclusion a b).hom) z = _
    rwa [← SFT.comp_hom, right_inclusion]

theorem excision [IsClosedImmersion a.hom] [IsClosedImmersion b.hom] :
    IsProperExcision (left a b).hom (right a b).hom :=
  excision_of_closed_cover _ _ fun x hx =>
    (show x ∈ Set.range (left a b).hom ∪ Set.range (right a b).hom by
      rw [cover]; trivial).resolve_left hx

end ClosedUnion
end StackMHS.Geometry
