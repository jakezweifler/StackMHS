module

public import StackMHS.Boundary.Orbit
public import StackMHS.Boundary.LabelAction

/-!
# Orbits of geometric boundary cells

A permutation action on the closed pieces induces an action on the
symmetric Δ-complex of ordered distinct intersections. The orbit cells
are actual orbits of path components, with face maps inherited from the
intersections. We identify the signed chains of this complex with the
finite quotient model used in the weight computation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Weights.SimplicialTower

namespace StackMHS.Boundary

namespace GroupComplex

variable {G : Type} [Group G] {K : ChainComplex (ModuleCat.{0} ℚ) ℕ}
  {a a' : G →* CategoryTheory.End K}

theorem projection_congr (h : a = a') :
    projection a ≫ (eqToIso (congrArg quotient h)).hom = projection a' := by
  subst a'
  simp

end GroupComplex

namespace ClosedFamily.LabelAction

variable {S : Scheme.{0}} {Z X : SFT S} {ι G : Type} [Group G] [Finite ι]
  [IsLocallyNoetherian S] {D : ClosedFamily Z ι} {u : Z ⟶ X}
  (b : LabelAction D u G) (s : S.pt ℂ)

/-- On the augmentation use the action on the ambient components.
On a stratum transport both the labels and the path component. -/
def actCell (g : G) (n : ℕ) : (D.strata s u).Cell n → (D.strata s u).Cell n := by
  cases n with
  | zero => exact componentMap s (b.ambient g).asHom
  | succ n =>
    exact fun ⟨t, x⟩ =>
      ⟨t.trans (b.label g).toEmbedding, componentMap s ((b.atElement g).stratumMap t) x⟩

theorem actCell_include (g : G) (n : ℕ) (x : (D.strata s u).Cell n) :
    D.strataIn s u n (b.actCell s g n x) =
      ((b.atElement g).toMap.branches s).app n (D.strataIn s u n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨t, x⟩ := x
    exact ((b.atElement g).branches_apply s t x).symm

/-- The induced automorphisms commute with all branch injections. -/
def actStrata (g : G) : Branches.Hom (D.strata s u) (D.strata s u) where
  app := b.actCell s g
  naturality := by
    intro m n i x
    apply D.strataIn_injective s u m
    change D.strataIn s u m (b.actCell s g m (D.pullStratum s u i x)) =
      D.strataIn s u m (D.pullStratum s u i (b.actCell s g n x))
    rw [b.actCell_include, D.strataIn_pull, D.strataIn_pull, b.actCell_include,
      Branches.Hom.naturality]

/-- A genuine action on the symmetric Δ-complex of distinct strata. -/
def action : Branches.Action (D.strata s u) G where
  act := b.actStrata s
  one := by
    apply Branches.Hom.ext
    funext n x
    apply D.strataIn_injective s u n
    change D.strataIn s u n (b.actCell s 1 n x) = D.strataIn s u n x
    rw [b.actCell_include, b.atElement_one, LabelMap.toMap_id, Map.branches_id]
    rfl
  mul g h := by
    apply Branches.Hom.ext
    funext n x
    apply D.strataIn_injective s u n
    change D.strataIn s u n (b.actCell s (g * h) n x) =
      D.strataIn s u n (b.actCell s g n (b.actCell s h n x))
    rw [b.actCell_include, b.actCell_include, b.actCell_include, b.atElement_mul,
      LabelMap.toMap_comp, Map.branches_comp]
    rfl

/-- The quotient boundary complex has one ordered cell for each orbit. -/
abbrev orbitComplex := (b.action s).quotient

theorem finite_orbit (n : ℕ) : Finite ((b.orbitComplex s).Cell n) :=
  let := D.finite_strata s u n
  (b.action s).finite_cells

theorem finite_orbit_chains (n : ℕ) : FiniteDimensional ℚ ((b.orbitComplex s).chains.X n) :=
  let := b.finite_orbit s n
  Branches.finiteDimensional_chains (b.orbitComplex s)

/-- Taking signed chains of the geometric action recovers the chain action
obtained by transporting through all ordered Čech tuples. -/
theorem action_chains : (b.action s).onChains = b.onChains s := by
  apply MonoidHom.ext
  intro g
  apply CategoryTheory.End.ext
  change (b.actStrata s g).chainsMap = (b.atElement g).toMap.strataChains s
  apply (cancel_mono (D.strataIso s u).hom).mp
  rw [Map.strataChains_include]
  have h : (D.strataInclusion s u).comp (b.actStrata s g) =
      ((b.atElement g).toMap.branches s).comp (D.strataInclusion s u) :=
    Branches.Hom.ext (funext fun n => funext (b.actCell_include s g n))
  change (b.actStrata s g).chainsMap ≫ (D.strataInclusion s u).chainsMap =
    (D.strataInclusion s u).chainsMap ≫ ((b.atElement g).toMap.branches s).chainsMap
  rw [← Branches.Hom.chainsMap_comp, h, Branches.Hom.chainsMap_comp]

/-- The signed chain complex of actual orbit cells, in the group
coinvariant presentation. -/
def orbitIso : b.quotientChains s ≅ (b.orbitComplex s).chains :=
  eqToIso (congrArg GroupComplex.quotient (b.action_chains s).symm) ≪≫ (b.action s).chainsIso

@[reassoc] theorem projection_orbitIso :
    GroupComplex.projection (b.onChains s) ≫ (b.orbitIso s).hom =
      (b.action s).projection.chainsMap := by
  rw [orbitIso, Iso.trans_hom, ← Category.assoc, GroupComplex.projection_congr (b.action_chains s).symm,
    Branches.Action.projection_chainsIso]

/-- The orbit isomorphism identifies the two natural generators. -/
theorem orbitIso_generator {n : ℕ} (x : (D.strata s u).Cell n) :
    (b.orbitIso s).hom.f n (b.generator s x) =
      (b.orbitComplex s).generator ((b.action s).orbit x) := by
  rw [generator, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, b.projection_orbitIso]
  exact (b.action s).projection.onChains_generator x

/-- Ordered cells in reduced degree n are orbits of labelled components of
intersections of n + 1 distinct pieces. -/
theorem orbit_eq_iff {n : ℕ} (x y : D.StratumCell s u (n + 1)) :
    (b.action s).orbit (n := n + 1) x = (b.action s).orbit (n := n + 1) y ↔
      ∃ g, b.actCell s g (n + 1) y = x := (b.action s).orbit_eq_iff _ _

end ClosedFamily.LabelAction

end StackMHS.Boundary
