module

public import StackMHS.Weights.FirstPageRows
public import StackMHS.Weights.RelativeBisimplicialAtlas
public import StackMHS.Boundary.PresentationWeightZero

/-!
# The signed normal crossings spectral sequence in mixed Hodge structures

For every finite range N, the signed first page is geometric through total
degree N+1. Its differential through N is alternating pullback, including
the outgoing maps from degree N. The filtration abuts in each degree
n ≤ N to the stable relative cohomology of the presented pair.

The two cutoffs of the underlying Čech tower are N+3. Good truncation
changes the first page through degree N+2, using the comparison on
homology of the rows. This leaves all higher pages and the filtration
of the actual relative cone unchanged. No degeneration assumption enters.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace StackMHS.Boundary.NCAtlas

open Weights Betti

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ) (N : ℕ)

abbrev signedRows (q : ℕ) := (A.distinctRow s q).cochains

/-- Row homology of the genuine sign subspaces agrees with the normalized
Čech calculation on both sides of the requested range. -/
def signedRowsIso (p q : ℕ) (h : p + q ≤ N + 2) :
    (A.signedRows s q).homology p ≅
      ((A.relativeSequence s (N+3) (N+3)).page 1).homology (p,q) :=
  A.distinctHomologyIso s (N+3) p q (by omega) (by omega)

/-- The normal crossings spectral sequence for computation through N. -/
def signedSequence : CohomologicalSpectralSequenceNat MHSCat.{0} 1 :=
  FirstPage.sequence (A.relativeSequence s (N+3) (N+3)) (A.signedRows s) (N+2)
    (A.signedRowsIso s N)

/-- Column p of the first page is the sign subspace of Hᵠ of the
ordered distinct branch space. The arity-zero term is the augmentation. -/
def signedFirst (p q : ℕ) (h : p + q ≤ N + 1) :
    ((A.signedSequence s N).page 1).X (p,q) ≅ (A.distinctRow s q).term p :=
  FirstPage.termIso _ _ _ (A.signedRowsIso s N) p q (by omega)

theorem signedFirst_d (p q : ℕ) (h : p + q ≤ N) :
    ((A.signedSequence s N).page 1).d (p,q) (p+1,q) ≫
      (A.signedFirst s N (p+1) q (by omega)).hom =
    (A.signedFirst s N p q (by omega)).hom ≫
      MHSCat.ofHom ((A.distinctRow s q).differential p) := by
  have t := FirstPage.termIso_d _ _ _ (A.signedRowsIso s N) p q (by omega)
  erw [BranchRow.cochains_d] at t
  exact t

/-- The second page is cohomology of the geometric signed row. -/
def signedSecond (p q : ℕ) (h : p + q ≤ N) :
    ((A.signedSequence s N).page 2).X (p,q) ≅ (A.signedRows s q).homology p :=
  FirstPage.secondIso _ _ _ (A.signedRowsIso s N) p q (by omega)

theorem signedSequence_after (r : ℤ) (hr : 2 ≤ r) :
    (A.signedSequence s N).page r = (A.relativeSequence s (N+3) (N+3)).page r :=
  FirstPage.page_after _ _ _ (A.signedRowsIso s N) r hr

/-- The associated graded of the filtration on relative Betti cohomology
is the stable diagonal in the actual category of mixed Hodge structures. -/
def signedAbutment (n : ℕ) (h : n ≤ N) :
    Abutment (A.signedSequence s N) n ((SimplicialPair.cohomology s n).obj (op A.pair)) :=
  FirstPage.abutment _ _ _ (A.signedRowsIso s N)
    (A.relativeAbutment s (by omega) (by omega))

/-- Abutment on the localized stack pair, with arbitrary base embedding. -/
def signedPresentationAbutment (n : ℕ) (h : n ≤ N) :
    Abutment (A.signedSequence s N) n
      (Presentation.Pair.cohomology s n A.presentationPair) :=
  (A.signedAbutment s N n h).transport
    ((SimplicialPair.cohomology s n).mapIso A.presentationPairIso.op)

end StackMHS.Boundary.NCAtlas
