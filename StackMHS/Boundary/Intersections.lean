module

public import StackMHS.Boundary.ClosedFamily
public import StackMHS.Descent.CechBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Scheme-theoretic intersections of the components of a closed cover

Use the actual wide pullback of the chosen closed immersions. Its map to
the base is a monomorphism. In particular repetition and reordering of
components induce canonical isomorphisms of intersections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open StackMHS.Descent.CechBaseChange
open scoped Simplicial

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z : SFT S} {ι : Type} (D : ClosedFamily Z ι)

section Intersections

variable {I J : Type} [Finite I] [Finite J] (t : I → ι) (u : J → ι)

/-- The intersection indexed by an arbitrary tuple, keeping scheme structures. -/
abbrev stratum : SFT S :=
  widePullback Z (fun i => D.piece (t i)) (fun i => D.inc (t i))

abbrev stratumBase : D.stratum t ⟶ Z :=
  WidePullback.base (objs := fun i => D.piece (t i)) (fun i => D.inc (t i))

abbrev stratumProj (i : I) : D.stratum t ⟶ D.piece (t i) :=
  WidePullback.π (objs := fun i => D.piece (t i)) (fun i => D.inc (t i)) i

@[simp, reassoc] theorem stratumProj_inc (i : I) :
    D.stratumProj t i ≫ D.inc (t i) = D.stratumBase t := WidePullback.π_arrow _ _

instance inc_mono (k : ι) : Mono (D.inc k) :=
  (SFT.forget S).mono_of_mono_map (by change Mono (D.inc k).hom; infer_instance)

instance stratumBase_mono : Mono (D.stratumBase t) := by
  constructor
  intro T x y h
  refine WidePullback.hom_ext (objs := fun i => D.piece (t i)) (fun i => D.inc (t i)) x y ?_ h
  intro i
  rw [← cancel_mono (D.inc (t i)), Category.assoc, Category.assoc,
    WidePullback.π_arrow]
  exact h

/-- Factor a morphism through the intersection of its chosen closed loci. -/
def liftStratum {T : SFT S} (f : T ⟶ Z) (a : ∀ i, T ⟶ D.piece (t i))
    (h : ∀ i, a i ≫ D.inc (t i) = f) : T ⟶ D.stratum t :=
  WidePullback.lift (arrows := fun i => D.inc (t i)) f a h

@[simp, reassoc] theorem liftStratum_base {T : SFT S} (f : T ⟶ Z) (a h) :
    D.liftStratum t f a h ≫ D.stratumBase t = f := WidePullback.lift_base ..

@[simp, reassoc] theorem liftStratum_proj {T : SFT S} (f : T ⟶ Z) (a h) (i : I) :
    D.liftStratum t f a h ≫ D.stratumProj t i = a i := WidePullback.lift_π ..

/-- Restrict an intersection to a subfamily. The map is independent of
the witnesses to inclusion of the label sets. -/
def forgetTo (h : Set.range u ⊆ Set.range t) : D.stratum t ⟶ D.stratum u :=
  let a : ∀ j, ∃ f : D.stratum t ⟶ D.piece (u j), f ≫ D.inc (u j) = D.stratumBase t := by
    intro j
    obtain ⟨i, hi⟩ := h (Set.mem_range_self j)
    rw [← hi]
    exact ⟨_, D.stratumProj_inc t i⟩
  D.liftStratum u (D.stratumBase t) (fun j => (a j).choose) (fun j => (a j).choose_spec)

@[simp, reassoc] theorem forgetTo_base (h : Set.range u ⊆ Set.range t) :
    D.forgetTo t u h ≫ D.stratumBase u = D.stratumBase t :=
  D.liftStratum_base ..

def stratumIso (h : Set.range t = Set.range u) : D.stratum t ≅ D.stratum u where
  hom := D.forgetTo t u h.ge
  inv := D.forgetTo u t h.le
  hom_inv_id := by rw [← cancel_mono (D.stratumBase t)]; simp
  inv_hom_id := by rw [← cancel_mono (D.stratumBase u)]; simp

end Intersections

variable [Finite ι]

/-- Only the nonempty sets of distinct indices enter the smoothness hypothesis. -/
def SmoothIntersections : Prop :=
  ∀ U : Set ι, U.Nonempty → Smooth (D.stratum (fun k : U => k.val)).π

theorem smooth_stratum (h : D.SmoothIntersections) {I : Type} [Finite I] [Nonempty I]
    (t : I → ι) : Smooth (D.stratum t).π := by
  let e := D.stratumIso t (fun k : Set.range t => k.val) Subtype.range_val.symm
  have := h (Set.range t) (Set.range_nonempty t)
  rw [← e.hom.over]
  infer_instance

section Tuples

variable (n : ℕ) (t : Fin (n + 1) → ι)

/-- The Čech power with n+1 coordinates. -/
abbrev level : SFT S := D.arrow.cechNerve _⦋n⦌

abbrev levelBase : D.level n ⟶ Z := base D.arrow.hom (op ⦋n⦌)

abbrev coord (i : Fin (n + 1)) : D.level n ⟶ D.arrow.left := proj D.arrow.hom (op ⦋n⦌) i

@[simp, reassoc] theorem coord_comp (i : Fin (n + 1)) :
    D.coord n i ≫ D.arrow.hom = D.levelBase n := proj_comp ..

/-- Include one ordered intersection in the full Čech power. -/
def toLevel : D.stratum t ⟶ D.level n :=
  lift D.arrow.hom (op ⦋n⦌) (D.stratumBase t)
    (fun i => D.stratumProj t i ≫ D.summand (t i))
    (fun i => by rw [Category.assoc, summand_arrow, stratumProj_inc]; rfl)

@[simp, reassoc] theorem toLevel_base :
    D.toLevel n t ≫ D.levelBase n = D.stratumBase t := lift_base ..

@[simp, reassoc] theorem toLevel_coord (i : Fin (n + 1)) :
    D.toLevel n t ≫ D.coord n i = D.stratumProj t i ≫ D.summand (t i) := lift_proj ..

instance toLevel_mono : Mono (D.toLevel n t) :=
  mono_of_mono_fac (D.toLevel_base n t)

end Tuples

end StackMHS.Boundary.ClosedFamily
