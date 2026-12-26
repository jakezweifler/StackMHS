import StackMHS.Descent.CechZero

/-! Run via `lake env lean tests/Descent.lean`. -/

open CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti
open StackMHS.Descent.CechZero

#check @equalizerEquiv
#check @restrictZero_natural
#check @ofLocalSections
#check @ofLocalHomeomorph
#check @ofQuotient
#check @comparison_natural
#print axioms coneIso
#print axioms inCone_coneIso
#print axioms restrictZero_injective
#print axioms range_restrictZero
#print axioms equalizerEquiv
#print axioms restrictZero_natural
#print axioms exists_edge
#print axioms joined_of_localSections
#print axioms joined_of_quotient
#print axioms comparison_injective
#print axioms ofLocalSections
#print axioms ofLocalHomeomorph
#print axioms ofSplit
#print axioms ofQuotient
#print axioms comparison_natural
#print axioms ofLocalSections_symm_natural

variable (B : TopCat.{0})

/-- The projection with fiber the real line has a global section at zero. -/
example :
    Function.Bijective (comparison (B := B)
      (TopCat.ofHom (X := B × ℝ) ⟨Prod.fst, continuous_fst⟩) ℚ) := by
  let p : TopCat.of (B × ℝ) ⟶ B := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let s : B ⟶ TopCat.of (B × ℝ) :=
    TopCat.ofHom ⟨fun b => (b, 0), continuous_id.prodMk continuous_const⟩
  exact (ofSplit p ℚ s rfl).bijective

/-- Independence of the choice of lift of a base point. -/
example {E : TopCat.{0}} (p : E ⟶ B) (x : nerveH0 p ℤ)
    (z w : E) (h : p z = p w) :
    atVertex p ℤ x (vertex p z) = atVertex p ℤ x (vertex p w) :=
  atVertex_fiber p ℤ x _ _ (by rw [vertex_base_apply, vertex_base_apply, h])
