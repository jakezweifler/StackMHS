module

public import StackMHS.Hodge.Cell
public import StackMHS.Hodge.ExactAt

/-!
# Exactness of the cone sequence in mixed Hodge structures

The three consecutive triples are exact in the abelian category, not just
complexes of underlying vector spaces. Use exact functors on these triples
or the concrete weight, graded and Hodge level restrictions. The only
geometric input beyond Betti cohomology is `Geo.Mixed`.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] {X Y : Cell (SchFT K)}
  (s : K →+* ℂ) (f : X ⟶ Y) (i : ℤ) {j : ℤ} (h : i + 1 = j)

theorem exact_pull_pull :
    Function.Exact (cellPull s i (Cell.inCone f)).toLinearMap (cellPull s i f).toLinearMap :=
  Cell.exact_pullS_pullS (SFT.anFunctor (Sp.pt s)) ℚ f i

theorem exact_pull_delta :
    Function.Exact (cellPull s i f).toLinearMap (cellDelta s i f h).toLinearMap :=
  Cell.exact_pullS_δS (SFT.anFunctor (Sp.pt s)) ℚ f h

theorem exact_delta_pull :
    Function.Exact (cellDelta s i f h).toLinearMap
      (cellPull s j (Cell.inCone f)).toLinearMap :=
  Cell.exact_δS_pullS (SFT.anFunctor (Sp.pt s)) ℚ f h

/-- Hⁱ(cone f) → Hⁱ(Y) → Hⁱ(X). -/
def coneMiddle : ShortComplex MHSCat.{0} :=
  MHSCat.consecutive (MHSCat.ofHom (cellPull s i (Cell.inCone f)))
    (MHSCat.ofHom (cellPull s i f)) (exact_pull_pull s f i)

/-- Hⁱ(Y) → Hⁱ(X) → Hʲ(cone f). -/
def coneRight : ShortComplex MHSCat.{0} :=
  MHSCat.consecutive (MHSCat.ofHom (cellPull s i f)) (MHSCat.ofHom (cellDelta s i f h))
    (exact_pull_delta s f i h)

/-- Hⁱ(X) → Hʲ(cone f) → Hʲ(Y). -/
def coneLeft : ShortComplex MHSCat.{0} :=
  MHSCat.consecutive (MHSCat.ofHom (cellDelta s i f h))
    (MHSCat.ofHom (cellPull s j (Cell.inCone f))) (exact_delta_pull s f i h)

theorem coneMiddle_exact : (coneMiddle s f i).Exact :=
  (MHSCat.exact_iff _).mpr (exact_pull_pull s f i)

theorem coneRight_exact : (coneRight s f i h).Exact :=
  (MHSCat.exact_iff _).mpr (exact_pull_delta s f i h)

theorem coneLeft_exact : (coneLeft s f i h).Exact :=
  (MHSCat.exact_iff _).mpr (exact_delta_pull s f i h)

/-- Exactness on actual rational subspaces, including both sides of the boundary. -/
theorem weight_cone_exact (w : ℤ) :
    Function.Exact ((cellPull s i (Cell.inCone f)).weightMap w)
      ((cellPull s i f).weightMap w) ∧
    Function.Exact ((cellPull s i f).weightMap w) (weightConnecting s i w f h) ∧
    Function.Exact (weightConnecting s i w f h) ((cellPull s j (Cell.inCone f)).weightMap w) :=
  ⟨MHS.Hom.weight_exact _ _ (exact_pull_pull s f i) w,
   MHS.Hom.weight_exact (cellPull s i f) (cellDelta s i f h) (exact_pull_delta s f i h) w,
   MHS.Hom.weight_exact (cellDelta s i f h) (cellPull s j (Cell.inCone f))
     (exact_delta_pull s f i h) w⟩

theorem grWeight_cone_exact (w : ℤ) :
    Function.Exact ((cellPull s i (Cell.inCone f)).grWeightMap w)
      ((cellPull s i f).grWeightMap w) ∧
    Function.Exact ((cellPull s i f).grWeightMap w) ((cellDelta s i f h).grWeightMap w) ∧
    Function.Exact ((cellDelta s i f h).grWeightMap w)
      ((cellPull s j (Cell.inCone f)).grWeightMap w) :=
  ⟨MHS.Hom.grWeight_exact _ _ (exact_pull_pull s f i) w,
   MHS.Hom.grWeight_exact _ _ (exact_pull_delta s f i h) w,
   MHS.Hom.grWeight_exact _ _ (exact_delta_pull s f i h) w⟩

theorem hodge_cone_exact (p : ℤ) :
    Function.Exact ((cellPull s i (Cell.inCone f)).hodgeMap p)
      ((cellPull s i f).hodgeMap p) ∧
    Function.Exact ((cellPull s i f).hodgeMap p) ((cellDelta s i f h).hodgeMap p) ∧
    Function.Exact ((cellDelta s i f h).hodgeMap p) ((cellPull s j (Cell.inCone f)).hodgeMap p) :=
  ⟨MHS.Hom.hodge_exact _ _ (exact_pull_pull s f i) p,
   MHS.Hom.hodge_exact _ _ (exact_pull_delta s f i h) p,
   MHS.Hom.hodge_exact _ _ (exact_delta_pull s f i h) p⟩

end StackMHS.Betti
