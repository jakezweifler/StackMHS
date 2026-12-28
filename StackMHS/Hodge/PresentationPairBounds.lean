module

public import StackMHS.Hodge.PresentationPairExact
public import StackMHS.Weights.ProjectiveNerve

/-!
# Weight bounds for localized pairs of presentations

For any map of simplicial schemes, the relative group in degree i has
weights in [0,2i], and in [0,i] if both ends are levelwise proper.
On either side of the relative term in the long exact sequence are the
ordinary groups of degrees i - 1 and i. Exactness of each weight grade
gives the bounds without assumptions on the map of diagrams.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Descent.Groupoid StackMHS.Weights StackMHS.MHSCat
open scoped Simplicial

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (X : Pair K)

/-- The bounds on the two adjacent absolute groups suffice. -/
theorem weightsBetween {a b : ℤ}
    (hl : WeightsBetween ((simplicialFunctor s (i-1)).obj (op X.left)) a b)
    (hr : WeightsBetween ((simplicialFunctor s i).obj (op X.right)) a b) :
    WeightsBetween ((cohomology s i).obj (op X)) a b := by
  intro m hm
  have he := consecutive_exact ((connecting s (i-1) (sub_add_cancel i 1)).app (op X))
    ((projection s i).app (op X)) (exact_left s _ X _)
  exact (he.map (grWeight m)).isZero_of_both_isZero (hl m hm) (hr m hm)

/-- General bounds, including singular and nonproper simplicial pairs. -/
theorem weights :
    ((cohomology s i).obj (op X)).str.W (-1) = ⊥ ∧
      ((cohomology s i).obj (op X)).str.W (2*i) = ⊤ := by
  have hl := simplicial_weight_bounds s (i-1) X.left
  have hr := simplicial_weight_bounds s i X.right
  have h := weightsBetween s i X (a := 0) (b := 2*i)
    (.of_bounds hl.1 (top_unique (hl.2.ge.trans
      ((simplicialMHS s (i-1) X.left).monoW (by omega)))))
    (.of_bounds hr.1 hr.2)
  exact ⟨h.lower _ (by decide), h.upper _ le_rfl⟩

theorem proper_upper (hl : ∀ p : ℕ, IsProper (X.left _⦋p⦌).π)
    (hr : ∀ p : ℕ, IsProper (X.right _⦋p⦌).π) :
    ((cohomology s i).obj (op X)).str.W i = ⊤ := by
  have h := weightsBetween s i X (a := 0) (b := i)
    (.of_bounds (simplicial_weight_bounds s (i-1) X.left).1
      ((SimplicialTower.proper_weight_bounds s X.left hl (i-1)).upper i (by omega)))
    (SimplicialTower.proper_weight_bounds s X.right hr i)
  exact h.upper i le_rfl

end StackMHS.Betti.SimplicialPair

namespace StackMHS.Presentation.Pair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (P : Pair (Sp K))

/-- Relative weights of a groupoid presentation pair, in every integer degree. -/
theorem weights :
    (cohomology s i P).str.W (-1) = ⊥ ∧ (cohomology s i P).str.W (2*i) = ⊤ :=
  Betti.SimplicialPair.weights s i ((nerves _).obj P)

/-- The same bounds on every object of the localized category. -/
theorem localized_weights (A : Localized (Sp K)) :
    ((localized s i).obj (op A)).str.W (-1) = ⊥ ∧
      ((localized s i).obj (op A)).str.W (2*i) = ⊤ :=
  weights s i A.as.obj

theorem isZero_of_neg (hi : i < 0) : IsZero (cohomology s i P) := by
  have h : WeightsBetween (cohomology s i P) 0 (2*i) :=
    .of_bounds (weights s i P).1 (weights s i P).2
  exact (IsZero.iff_id_eq_zero _).mpr (h.hom_eq_zero h (by omega) _)

/-- Properness of the object schemes and sources gives the sharper upper bound. -/
theorem proper_upper [IsProper (Descent.Groupoid.objects (Arrow.left P).groupoid).π]
    [IsProper (source (Arrow.left P).groupoid).hom] [IsProper (Descent.Groupoid.objects (Arrow.right P).groupoid).π]
    [IsProper (source (Arrow.right P).groupoid).hom] : (cohomology s i P).str.W i = ⊤ :=
  Betti.SimplicialPair.proper_upper s i ((nerves _).obj P)
    (level_proper (Arrow.left P).groupoid) (level_proper (Arrow.right P).groupoid)

end StackMHS.Presentation.Pair
