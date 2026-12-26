module

public import StackMHS.Hodge.CellBounds
public import StackMHS.Descent.SimplicialBetti
public import StackMHS.Hodge.Abelian

/-!
# The MHS on stabilized Betti cohomology of a simplicial diagram

For cohomological degree i we use the alternating face complex through
`max (i + 1) 0`. Restriction from any longer truncation is a morphism of
geometric MHS. Its inverse preserves the filtrations by strictness, since
the underlying Betti map is already an isomorphism. Thus independence of
the cutoff is a natural isomorphism in mixed Hodge structures.

We assume `Geo.Mixed` for finite formal complexes. Independence of an atlas
will additionally require a descent comparison on the underlying rational
Betti groups.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
  {X Y : SimplicialObject (SchFT K)} {n m : ℕ}

/-- Betti cohomology of a finite truncation with its mixed Hodge structure. -/
def truncatedFunctor (n : ℕ) : (SimplicialObject (SchFT K))ᵒᵖ ⥤ MHSCat.{0} :=
  (functor (SchFT K) n).op ⋙ cellFunctor s i

/-- The stable rational MHS on a simplicial scheme. -/
def simplicialMHS (X : SimplicialObject (SchFT K)) : MHS (HB (Sp.pt s) ℚ X i) :=
  cellMHS (obj (stableLevel 0 i) X) s i

/-- Cohomology is contravariant for arbitrary simplicial maps. -/
def simplicialPull (f : X ⟶ Y) : MHS.Hom (simplicialMHS s i Y) (simplicialMHS s i X) :=
  cellPull s i (map (stableLevel 0 i) f)

@[simp] theorem simplicialPull_toLinearMap (f : X ⟶ Y) :
    (simplicialPull s i f).toLinearMap = pullB (Sp.pt s) ℚ i f := rfl

abbrev simplicialFunctor : (SimplicialObject (SchFT K))ᵒᵖ ⥤ MHSCat.{0} :=
  truncatedFunctor s i (stableLevel 0 i)

/-- Restriction to the stable level is an actual MHS map. -/
def compareTruncation (X : SimplicialObject (SchFT K)) (h : i < (n : ℤ)) :
    MHS.Hom (cellMHS (obj n X) s i) (simplicialMHS s i X) :=
  cellPull s i (incl X (show stableLevel 0 i ≤ n from stableLevel_le.mpr (by omega)))

@[simp] theorem compareTruncation_toLinearMap (X : SimplicialObject (SchFT K))
    (h : i < (n : ℤ)) :
    (compareTruncation s i X h).toLinearMap = (compareB (Sp.pt s) ℚ X h).toLinearMap := rfl

theorem compareTruncation_bijective (X : SimplicialObject (SchFT K)) (h : i < (n : ℤ)) :
    Function.Bijective (compareTruncation s i X h).toLinearMap :=
  (compareB (Sp.pt s) ℚ X h).bijective

theorem compareTruncation_natural (h : i < (n : ℤ)) (f : X ⟶ Y) :
    (simplicialPull s i f).comp (compareTruncation s i Y h) =
      (compareTruncation s i X h).comp (cellPull s i (map n f)) :=
  MHS.Hom.ext (LinearMap.ext (compareS_natural (SFT.anFunctor (Sp.pt s)) ℚ h f))

theorem compareTruncation_trans (X : SimplicialObject (SchFT K)) (hnm : n ≤ m)
    (h : i < (n : ℤ)) :
    (compareTruncation s i X h).comp (cellPull s i (incl X hnm)) =
      compareTruncation s i X (show i < (m : ℤ) by omega) :=
  MHS.Hom.ext (LinearMap.ext (compareS_trans (SFT.anFunctor (Sp.pt s)) ℚ X hnm h))

/-- Independence of truncation, natural in the simplicial scheme. -/
def truncationIso (h : i < (n : ℤ)) : truncatedFunctor s i n ≅ simplicialFunctor s i :=
  NatIso.ofComponents (fun X => by
    let f : (truncatedFunctor s i n).obj X ⟶ (simplicialFunctor s i).obj X :=
      MHSCat.ofHom (compareTruncation s i X.unop h)
    have hf : IsIso f := (MHSCat.isIso_iff_bijective f).mpr
      (compareTruncation_bijective s i X.unop h)
    exact asIso f) (by
      intro X Y f
      exact (compareTruncation_natural s i h f.unop).symm)

/-- A rational descent isomorphism induced by a simplicial map is strict in both directions. -/
theorem simplicial_isIso_iff (f : X ⟶ Y) :
    IsIso ((simplicialFunctor s i).map f.op) ↔ Function.Bijective (pullB (Sp.pt s) ℚ i f) :=
  MHSCat.isIso_iff_bijective _

omit [Geo.Mixed] in
private theorem deg_nonnegative (X : SimplicialObject (SchFT K)) (n : ℕ) :
    ∀ a, 0 ≤ (obj n X).deg a :=
  fun _ => Int.natCast_nonneg _

theorem simplicial_weight_bounds (X : SimplicialObject (SchFT K)) :
    (simplicialMHS s i X).W (-1) = ⊥ ∧ (simplicialMHS s i X).W (2 * i) = ⊤ :=
  ⟨cellMHS_nonnegative _ _ _ _ (by decide),
    cellMHS_weight_top _ _ _ (deg_nonnegative X _) _ le_rfl⟩

theorem simplicial_zero_eq (X : SimplicialObject (SchFT K)) :
    simplicialMHS s 0 X = MHS.tateSpace _ 0 :=
  cellMHS_zero_eq _ _ (deg_nonnegative X _)

end StackMHS.Betti
