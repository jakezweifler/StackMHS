import StackMHS.Duality.GermRelativeComparison

open CategoryTheory Opposite AlgebraicGeometry Topology
open OAI.NumberTheory.Transcendence
open StackMHS.Betti.GermSum
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

#print axioms mem_vanishing
#print axioms mem_vanishing_iff
#print axioms zoneToVanishing_bijective
#print axioms pull_vanishing
#print axioms pull_surjective_of_injective
#print axioms pull_surjective
#print axioms restrictAlong_surjective
#print axioms ker_restrictAlong_acyclic
#print axioms toKernel_qiso
#print axioms toRelative_qiso
#print axioms Relative.diagram
#print axioms Relative.column_ge
#print axioms Relative.mem_locus_of_drop
#print axioms Relative.average_mem
#print axioms Relative.positiveRows
#print axioms Relative.invariantEquiv
#print axioms Relative.inclusion_qiso
#print axioms Relative.project_qiso
#print axioms Relative.toTotalFiber_qiso
#print axioms Relative.comparison_fst
#print axioms Relative.comparison_snd
#print axioms Relative.comparison_bijective
#print axioms Relative.compareStable

#check @toRelative_qiso
#check @Relative.positiveRows
#check @Relative.toTotalFiber_qiso
#check @Relative.compareStable

section

variable {X : Type} [TopologicalSpace X] (S : Set X)

example (i : ℤ) : Function.Surjective ((pull (⟨Subtype.val,continuous_subtypeVal⟩ :
    C(S,X))).f i) :=
  pull_surjective_of_injective _ Subtype.val_injective i

end

noncomputable section

variable {S : Scheme.{0}} (s : S.pt ℂ) (X : Arrow (SimplicialObject (SFT S)))
    [∀ i : ℕ, IsClosedImmersion (X.hom.app (op ⦋i⦌)).hom]
    (h : Faces X.right) (hp : IsCartesian X.hom)
    {c : (cochains (level s X.right 0)).E 0} (hn : Normalized s h c)

example : (Relative.invariant s X).H 2 ≃ₗ[ℚ]
    (Cx.fiber (Cell.pull (diagram (SFT.anFunctor s)) (SimplicialCell.map 3 X.hom))).H 2 :=
  Relative.compare s X h hp hn (by norm_num)

end
