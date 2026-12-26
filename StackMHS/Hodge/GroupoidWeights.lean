module

public import StackMHS.Hodge.Groupoid
public import StackMHS.Geometry.GroupoidLevels
public import StackMHS.Weights.ConvergenceCriterion

/-!
# Weight zero of a scheme groupoid

For a smooth groupoid with smooth object scheme and quasi-projective
objects and arrows, the cohomology of the alternating complex of
functions on the path components of the nerve is W₀ of its rational
cohomology. This comparison respects groupoid homomorphisms. The
projective version detects equivalences on all grades.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite HomologicalComplex
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.Weights.SimplicialTower

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Functions on components of the schemes of composable arrows. -/
abbrev components := componentCochains (Sp.pt s) (Descent.Groupoid.nerve G)

variable [Smooth (objects G).π] [Smooth (source G).hom]

section Smooth

variable [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π]

def weightZero (n : ℕ) : (components s G).homology n ≃ₗ[ℚ] (structureOnNerve s n G).W 0 :=
  componentWeightZeroEquiv s (Descent.Groupoid.nerve G)
    (fun p _ => level_smooth G p) (fun p _ => level_quasiProjective G p) (Nat.lt_succ_self n)

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [Smooth (objects H).π] [Smooth (source H).hom]
    [IsQuasiProjective (objects H).π] [IsQuasiProjective (arrows H).π]
    (f : GroupoidScheme.Hom G H)

theorem weightZero_natural (n : ℕ) (x : (components s H).homology n) :
    weightZero s G n (homologyMap (componentPull (Sp.pt s) (nerveMap f)) n x) =
      (MHSCat.hom (pull s n f)).weightMap 0 (weightZero s H n x) :=
  componentWeightZeroEquiv_naturality s (nerveMap f)
    (fun p _ => level_smooth H p) (fun p _ => level_smooth G p)
    (fun p _ => level_quasiProjective H p) (fun p _ => level_quasiProjective G p)
    (Nat.lt_succ_self n) x

theorem isIso_weightZero_iff (n : ℕ) :
    IsIso ((MHSCat.weight 0).map (pull s n f)) ↔
      QuasiIsoAt (componentPull (Sp.pt s) (nerveMap f)) n :=
  isIso_weightZero_iff_components s (nerveMap f)
    (fun p _ => level_smooth H p) (fun p _ => level_smooth G p)
    (fun p _ => level_quasiProjective H p) (fun p _ => level_quasiProjective G p)
    (Nat.lt_succ_self n)

theorem components_of_descent (hf : ∀ i : ℕ, IsIso (pull s i f)) :
    QuasiIso (componentPull (Sp.pt s) (nerveMap f)) :=
  quasiIso_components_of_bijective s (nerveMap f)
    (level_quasiProjective H) (level_quasiProjective G) (level_smooth H) (level_smooth G)
    (fun i => (MHSCat.isIso_iff_bijective _).mp (hf i))

end Smooth

section Projective

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [Smooth (objects H).π] [Smooth (source H).hom]
    [IsProjective (objects G).π] [IsProjective (arrows G).π]
    [IsProjective (objects H).π] [IsProjective (arrows H).π]

theorem isIso_iff_rows_quasiIso (f : GroupoidScheme.Hom G H) :
    (∀ i : ℕ, IsIso (pull s i f)) ↔
      ∀ q : ℕ, QuasiIso (rowPull s (Descent.Groupoid.nerve H) q (nerveMap f)) := by
  simp only [MHSCat.isIso_iff_bijective, pull_linear]
  exact bijective_all_iff_rows s (nerveMap f) (level_smooth H) (level_smooth G)
    (level_projective H) (level_projective G)

end Projective

end StackMHS.GroupoidBetti
