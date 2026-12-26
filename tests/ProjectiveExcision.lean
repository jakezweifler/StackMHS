import StackMHS.Weights.ProjectiveExcision

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

-- A compatibility over the possibly singular exceptional locus suffices.
example {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {X Y Z : SchFT K} [IsProper X.π]
    (p : Y ⟶ X) (z : Z ⟶ X) (he : IsProperExcision z.hom p.hom)
    (y : schemeTopGrade s i Y) (v : schemeTopGrade s i Z)
    (h : (schemePull s i (pullback.snd z p)).grWeightMap i y =
      (schemePull s i (pullback.fst z p)).grWeightMap i v) :
    ∃! x : schemeTopGrade s i X, (schemePull s i p).grWeightMap i x = y ∧
      (schemePull s i z).grWeightMap i x = v := by
  have sq := properExcision_top_isPullback s i p z he
  obtain ⟨x,hx,hz⟩ := MHSCat.pullback_lift sq y v h
  exact ⟨x,⟨hx,hz⟩,fun _ h => MHSCat.pullback_joint sq (h.1.trans hx.symm) (h.2.trans hz.symm)⟩

#check @MHSCat.pullback_of_exact_rows
#check @schemeTopPull_isPullback
#check @properExcision_top_isPullback
#print axioms MHSCat.pullback_joint
#print axioms MHSCat.pullback_lift
#print axioms MHSCat.pullback_of_exact_rows
#print axioms schemeTopPull_id
#print axioms schemeTopPull_comp
#print axioms schemeTopPull_isPullback
#print axioms properExcision_top_isPullback
