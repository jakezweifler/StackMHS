module

import StackMHS.Duality.OpenPDCovering
import StackMHS.Duality.Poincare

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.Analytic
open StackMHS StackMHS.Betti StackMHS.Betti.GermSum.Slice
open StackMHS.Betti.OpenPD

noncomputable section

#check @Cx.dual.equiv
#check @Cx.dual.qiso_union
#check @Cx.dual.qiso_iUnion
#check @Gluing.cover
#check @OpenPD.chain_qiso
#check @OpenPD.equiv
#check @OpenPD.openEquiv
#check @OpenPD.compactTrace
#check @OpenPD.bijective_compactCup
#check @OpenPD.compact_qiso
#check @OpenPD.compactTrace_eq
#check @OpenPD.compactTrace_push_local
#check @OpenPD.compactTrace_pull
#check @OpenPD.compactTrace_homeo

#print axioms Cx.dual.equiv
#print axioms Cx.dual.equiv_map
#print axioms Cx.dual.equiv_cup
#print axioms Cx.dual.shortExact
#print axioms Cx.dual.qiso
#print axioms Cx.dual.qiso_union
#print axioms Cx.dual.qiso_iUnion
#print axioms Gluing.cover
#print axioms Gluing.of_local
#print axioms ord_shortExact
#print axioms supp_shortExact
#print axioms ord_disjoint
#print axioms supp_disjoint
#print axioms chain_natural
#print axioms perfect_gluing
#print axioms compact_convex_between
#print axioms supported_on_compact
#print axioms convex_vanish
#print axioms perfect_convex
#print axioms perfect_chart
#print axioms chain_qiso
#print axioms OpenPD.equiv
#print axioms equiv_natural
#print axioms openEquiv
#print axioms openEquiv_natural
#print axioms qiso_compactRead
#print axioms read_cup
#print axioms compactPush_read
#print axioms compactRead_natural
#print axioms compactTrace_natural
#print axioms compactCup_support
#print axioms bijective_compactCup
#print axioms compact_qiso
#print axioms supportEquiv_gen
#print axioms compactTrace_point
#print axioms compactPoint_span
#print axioms compactTrace_ext
#print axioms compactTrace_eq
#print axioms compactTrace_push
#print axioms compactPush_point_local
#print axioms compactTrace_push_local
#print axioms properPull_point
#print axioms compactTrace_pull_point
#print axioms compactTrace_pull
#print axioms compactTrace_homeo

variable {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) [Smooth X.π]
    {d : ℕ} (hd : ∀ x, X.π.rdim x = d) (A : Compactification X)
    (V : Set (X.pt (Sp.pt s))) (o : IsOpen V) {i k : ℤ} (e : i+k=2*d)

/-- An arbitrary analytic open of a smooth scheme need not itself be algebraic. -/
example : cohom ℚ V i ≃ₗ[ℚ] Module.Dual ℚ ((compact V).H k) :=
  Zone.allEquiv.trans (LinearEquiv.ofBijective _
    (bijective_compactCup ((A.pdPair hd).compactPair (Sp.pt s))
      (subVal V) o.isOpenEmbedding_subtypeVal e))

/-- Two compactifications of the ambient scheme give the same integral on V. -/
example (B : Compactification X) :
    compactTrace ((A.pdPair hd).compactPair (Sp.pt s)) (subVal V) o.isOpenEmbedding_subtypeVal =
    compactTrace ((B.pdPair hd).compactPair (Sp.pt s)) (subVal V) o.isOpenEmbedding_subtypeVal :=
  compactTrace_eq _ _ _ _ _ _ (fun y => HolIsoAt.subtype_val (o.mem_nhds y.property))
    (fun y => HolIsoAt.subtype_val (o.mem_nhds y.property))
