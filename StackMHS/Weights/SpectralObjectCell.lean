module

public import StackMHS.Weights.SpectralObjectCellInterval
public import StackMHS.Hodge.Cell
public import StackMHS.Hodge.ExactAt
public import Mathlib.Algebra.Homology.SpectralObject.Basic

/-!
# The mixed Hodge spectral object of a cell diagram

The input is a contravariant diagram of finite formal cells of separated
finite-type schemes over a field embedded in ℂ. Assuming the geometric
comparison and opposition theorem `Geo.Mixed`, its cone intervals carry
mixed Hodge structures on rational Betti cohomology. Pullback and the cone
boundary give a spectral object in `MHSCat`. Exactness is the octahedral
long exact sequence of the underlying cochain theory. No filtration on
cochains by mixed Hodge substructures is assumed.
-/

-- The geometric opposition theorem remains explicit in this module.
set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CellTower

variable {K : Type} [Field K] {I : Type*} [Category* I]
  (s : K →+* ℂ) (T : I ⥤ (Cell (SchFT K))ᵒᵖ)

/-- Rational singular cochains for the given embedding of the ground field. -/
abbrev cochains :=
  OAI.NumberTheory.Transcendence.Betti.via (SFT.anFunctor (Sp.pt s)) ℚ

variable [Geo.Mixed]

/-- The mixed Hodge morphism from the later interval to the preceding one. -/
def delta (D : ComposableArrows I 2) (n m : ℤ) (h : n + 1 = m) :
    (interval T ⋙ cellFunctor s n).obj ((functorArrows I 1 2 2).obj D) ⟶
      (interval T ⋙ cellFunctor s m).obj ((functorArrows I 0 1 2).obj D) :=
  MHSCat.ofHom ((cellDelta s n (transition T (D.map' 0 1)) h).comp
    (cellPull s n (Cell.inCone (transition T (D.map' 1 2)))))

/-- The abelian spectral object of the tower, with its actual cohomology
groups, connecting maps and exactness in mixed Hodge structures. -/
def spectralObject : Abelian.SpectralObject MHSCat.{0} I where
  H n := interval T ⋙ cellFunctor s n
  δ' n m h :=
    { app D := delta s T D n m h
      naturality D D' φ := by
        apply MHSCat.hom_ext
        apply LinearMap.ext
        exact δ_naturality T (cochains s) φ h }
  exact₁' n m h D :=
    (MHSCat.consecutive_exact (delta s T D n m h)
      ((interval T ⋙ cellFunctor s m).map ((mapFunctorArrows I 0 1 0 2 2).app D))
      ((intervalLES T D (cochains s)).left h)).exact_toComposableArrows
  exact₂' n D :=
    (MHSCat.consecutive_exact
      ((interval T ⋙ cellFunctor s n).map ((mapFunctorArrows I 0 1 0 2 2).app D))
      ((interval T ⋙ cellFunctor s n).map ((mapFunctorArrows I 0 2 1 2 2).app D))
      ((intervalLES T D (cochains s)).mid n)).exact_toComposableArrows
  exact₃' n m h D :=
    (MHSCat.consecutive_exact
      ((interval T ⋙ cellFunctor s n).map ((mapFunctorArrows I 0 2 1 2 2).app D))
      (delta s T D n m h) ((intervalLES T D (cochains s)).right h)).exact_toComposableArrows

/-- The connecting map is the pullback to the middle stage followed by its
boundary in the earlier interval. -/
theorem spectralObject_δ {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (n m : ℤ) (h : n + 1 = m) :
    (spectralObject s T).δ f g n m h =
      MHSCat.ofHom ((cellDelta s n (transition T f) h).comp
        (cellPull s n (Cell.inCone (transition T g)))) := rfl

variable {T} {T' : I ⥤ (Cell (SchFT K))ᵒᵖ}

/-- Maps of diagrams act on the spectral objects. -/
def spectralObjectMap (α : T ⟶ T') : spectralObject s T ⟶ spectralObject s T' where
  hom n := Functor.whiskerRight (intervalMap α) (cellFunctor s n)
  comm n m h _ _ _ f g := by
    apply MHSCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (δ_map (mk₂ f g) (cochains s) α h x).symm

/-- Functoriality of the mixed Hodge spectral object in the whole cell diagram. -/
def spectralObjectFunctor :
    (I ⥤ (Cell (SchFT K))ᵒᵖ) ⥤ Abelian.SpectralObject MHSCat.{0} I where
  obj T := spectralObject s T
  map α := spectralObjectMap s α
  map_id T := by
    apply Abelian.SpectralObject.Hom.ext
    funext n
    dsimp [spectralObjectMap]
    rw [intervalMap_id]
    exact Functor.whiskerRight_id' _
  map_comp α β := by
    apply Abelian.SpectralObject.Hom.ext
    funext n
    dsimp [spectralObjectMap]
    rw [intervalMap_comp]
    exact Functor.whiskerRight_comp _ _ _

end StackMHS.Weights.CellTower
