module

public import StackMHS.Betti.FiniteTransferScheme
public import StackMHS.Betti.FiniteTransferJoint
public import StackMHS.Betti.FiniteTransferSplit
public import StackMHS.Betti.Singular.Wrapper

/-!
# Relative transfer

A cartesian square over a proper étale map induces a wrong-way map on
the mapping fibers defining relative singular cohomology. This transfer
commutes with the maps in the long exact sequence, and splits pullback
for surjective maps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {A D E X : SFT S}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}

/-- Relative pullback, with the square oriented for base change. -/
abbrev pullPair (h : v ≫ p = q ≫ u) :=
  relPull ℚ (v.an s) (u.an s) (p.an s) (q.an s) (SFT.an_comm s h)

abbrev pullPairH (h : v ≫ p = q ≫ u) (i : ℤ) :=
  relPullH ℚ (v.an s) (u.an s) (p.an s) (q.an s) (SFT.an_comm s h) i

variable [IsProper p.hom] [Etale p.hom] (sq : IsPullback v q p u)

include sq in
omit [Etale p.hom] in
theorem proper_of_cart : IsProper q.hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (SFT.isPullback_hom sq) inferInstance

include sq in
omit [IsProper p.hom] in
theorem etale_of_cart : Etale q.hom :=
  MorphismProperty.of_isPullback (P := @Etale) (SFT.isPullback_hom sq) inferInstance

/-- Transfer on relative cochains, by commutation with restriction. -/
def relative : relCochain ℚ (v.an s) ⟶ₖ relCochain ℚ (u.an s) :=
  have := proper_of_cart sq
  have := etale_of_cart sq
  Cx.fiber.map (transfer s p) (transfer s q) (transfer_baseChange s sq).symm

/-- Transfer in relative rational cohomology. -/
def relativeH (i : ℤ) : relCohom ℚ (v.an s) i →ₗ[ℚ] relCohom ℚ (u.an s) i :=
  ((relative s sq).H i).toRatLinearMap

theorem pull_split (hp : Function.Surjective (p.an s)) :
    (relative s sq).comp (pullPair s sq.w) = Cx.Hom.id _ := by
  have := proper_of_cart sq
  have := etale_of_cart sq
  have hq : Function.Surjective (q.an s) := by
    intro d
    obtain ⟨y,hy⟩ := hp (u.an s d)
    obtain ⟨a, ⟨_,ha⟩, _⟩ := cart s sq d y hy
    exact ⟨a, ha⟩
  refine Cx.Hom.ext fun i x => Cx.fiber.ext ?_ ?_
  · exact congrArg (fun f => f.f i (Cx.fiber.fst x)) ((cover s p).transfer_pull hp)
  · exact congrArg (fun f => f.f (i-1) (Cx.fiber.snd x)) ((cover s q).transfer_pull hq)

theorem pullH_split [Surjective p.hom] {i : ℤ} (x : relCohom ℚ (u.an s) i) :
    relativeH s sq i (pullPairH s sq.w i x) = x := by
  change ((relative s sq).H i).comp ((pullPair s sq.w).H i) x = x
  rw [← Cx.Hom.comp_H, pull_split s sq (Descent.SchemeDescent.an_surjective s p),
    Cx.Hom.id_H]
  rfl

theorem relativeH_projection {i : ℤ} (x : relCohom ℚ (v.an s) i) :
    πH ℚ (u.an s) i (relativeH s sq i x) = transferH s p i (πH ℚ (v.an s) i x) := by
  change ((Cx.fiber.π (pull ℚ (u.an s))).H i).comp ((relative s sq).H i) x =
    ((transfer s p).H i).comp ((Cx.fiber.π (pull ℚ (v.an s))).H i) x
  rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
  rfl

theorem relativeH_delta [IsProper q.hom] [Etale q.hom] {i j : ℤ} (h : i+1=j)
    (x : cohom ℚ (A.pt s) i) :
    relativeH s sq j (δH ℚ (v.an s) h x) = δH ℚ (u.an s) h (transferH s q i x) :=
  (Cx.fiber.naturality (transfer s p) (transfer s q) (transfer_baseChange s sq).symm h x).symm

end StackMHS.Betti.FiniteTransfer
