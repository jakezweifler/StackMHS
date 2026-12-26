module

public import StackMHS.Hodge.ConeDescent

/-!
# Relative mixed Hodge structures of simplicial schemes

For a map D• → X• form the cone of the induced map of finite alternating
face complexes, using the same cutoff on both sides. The relative
cohomology is the stable cohomology of these cones. For degree i it is
enough to compare absolute groups in degrees i − 1 and i.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {n m : ℕ}

abbrev Pair (K : Type) [Field K] := Arrow (SimplicialObject (SchFT K))

/-- Apply the same alternating face truncation at both ends. -/
abbrev truncate (K : Type) [Field K] (n : ℕ) := (functor (SchFT K) n).mapArrow

abbrev stage (n : ℕ) := (truncate K n).op ⋙ Cone.cohomology s i

/-- Cohomology in degree i of the pair of simplicial schemes. -/
abbrev cohomology := stage s i (stableLevel 0 i)

theorem stable : i < (stableLevel 0 i : ℤ) := by
  simpa using (stableLevel_le (b := 0) (a := i)).mp le_rfl

/-- A map inducing isomorphisms on the four adjacent absolute groups
induces an isomorphism on relative cohomology. -/
theorem isIso {X Y : Pair K} (f : X ⟶ Y)
    (t₁ : IsIso ((simplicialFunctor s (i-1)).map f.right.op))
    (s₁ : IsIso ((simplicialFunctor s (i-1)).map f.left.op))
    (t₀ : IsIso ((simplicialFunctor s i).map f.right.op))
    (s₀ : IsIso ((simplicialFunctor s i).map f.left.op)) :
    IsIso ((cohomology s i).map f.op) := by
  have h₀ := stable i
  have h₁ : i - 1 < (stableLevel 0 i : ℤ) := by omega
  exact Cone.isIso s i ((truncate K (stableLevel 0 i)).map f)
    ((NatIso.isIso_map_iff (truncationIso s (i-1) h₁) f.right.op).mpr t₁)
    ((NatIso.isIso_map_iff (truncationIso s (i-1) h₁) f.left.op).mpr s₁)
    t₀ s₀

/-- Descent for finite group actions on pairs of simplicial schemes. -/
theorem descends {G : Type} [Group G] [Finite G] (A : OrbitMap G (Pair K))
    (t₁ : (A.applyFunctor Arrow.rightFunc).Descends (simplicialFunctor s (i-1)))
    (s₁ : (A.applyFunctor Arrow.leftFunc).Descends (simplicialFunctor s (i-1)))
    (t₀ : (A.applyFunctor Arrow.rightFunc).Descends (simplicialFunctor s i))
    (s₀ : (A.applyFunctor Arrow.leftFunc).Descends (simplicialFunctor s i)) :
    A.Descends (cohomology s i) := by
  have h₀ := stable i
  have h₁ : i - 1 < (stableLevel 0 i : ℤ) := by omega
  let e := (truncationIso s (i-1) h₁).symm
  have ht := t₁.of_iso e
  have hs := s₁.of_iso e
  have h := Cone.descends s i (A.applyFunctor (truncate K (stableLevel 0 i)))
    ⟨ht.inj, ht.lift⟩ ⟨hs.inj, hs.lift⟩ ⟨t₀.inj, t₀.lift⟩ ⟨s₀.inj, s₀.lift⟩
  exact ⟨h.inj, h.lift⟩

/-- Inclusion of shorter truncations as a map of pairs. -/
def inclusion (X : Pair K) (h : n ≤ m) :
    (truncate K n).obj X ⟶ (truncate K m).obj X :=
  Arrow.homMk' (incl X.left h) (incl X.right h) (incl_natural X.hom h).symm

@[reassoc] theorem inclusion_natural {X Y : Pair K} (f : X ⟶ Y) (h : n ≤ m) :
    (truncate K n).map f ≫ inclusion Y h =
      inclusion X h ≫ (truncate K m).map f :=
  Arrow.hom_ext _ _ (incl_natural f.left h) (incl_natural f.right h)

theorem incl_isIso (X : SimplicialObject (SchFT K)) (h : n ≤ m) (hn : i < (n : ℤ)) :
    IsIso ((cellFunctor s i).map (incl X h).op) := by
  let e := truncationIso s i hn
  let d := truncationIso s i (show i < (m : ℤ) by omega)
  have w : (cellFunctor s i).map (incl X h).op ≫ e.hom.app (op X) = d.hom.app (op X) :=
    compareTruncation_trans s i X h hn
  have hu : IsIso ((cellFunctor s i).map (incl X h).op ≫ e.hom.app (op X)) :=
    w.symm ▸ (inferInstance : IsIso (d.hom.app (op X)))
  have he : IsIso (e.hom.app (op X)) := (e.app (op X)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ he hu

/-- Stabilization for the actual map of relative complexes. -/
theorem inclusion_isIso (X : Pair K) (h : n ≤ m) (hn : i < (n : ℤ)) :
    IsIso ((Cone.cohomology s i).map (inclusion X h).op) :=
  Cone.isIso s i (inclusion X h)
    (incl_isIso s (i-1) X.right h (by omega)) (incl_isIso s (i-1) X.left h (by omega))
    (incl_isIso s i X.right h hn) (incl_isIso s i X.left h hn)

/-- The relative stabilization isomorphism is natural in the pair. -/
def stabilityIso (h : i < (n : ℤ)) : stage s i n ≅ cohomology s i :=
  let k : stableLevel 0 i ≤ n := stableLevel_le.mpr (by omega)
  NatIso.ofComponents (fun X => by
    letI := inclusion_isIso s i X.unop k (stable i)
    exact asIso ((Cone.cohomology s i).map (inclusion X.unop k).op))
    (fun f => FiniteDescent.pull_square (Cone.cohomology s i)
      (inclusion_natural f.unop k).symm)

end StackMHS.Betti.SimplicialPair
