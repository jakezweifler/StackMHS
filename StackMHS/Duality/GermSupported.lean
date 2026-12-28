module

public import StackMHS.Duality.GermRelativeContraction
public import StackMHS.Duality.GermSections

/-!
# Supported sections and the relative invariant complex

Vanishing on the complement and invariance on the ambient nerve are
commuting conditions on a cochain. This identifies the complex on which
the cup product is defined with the one used by relative descent.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum

open Sections

variable {S : Scheme.{0}} (s : S.pt ℂ) (P : Arrow (SimplicialObject (SFT S)))
    {i : ℤ}

abbrev relativeRows := invariantRows (Relative.diagram s) (Relative.augment P)
abbrev relativeVertex := Relative.subcomplex s P 0

theorem mem_relativeRows (x : (relativeVertex s P).cx.E i) :
    x ∈ relativeRows s P i ↔
      (relativeVertex s P).val x ∈ fixed (drop s P.right 0) (tip s P.right) i := by
  refine (mem_invariantRows (Relative.diagram s) (Relative.augment P) x).trans ?_
  refine Iff.trans ?_ (mem_fixed _ _ _).symm
  exact (Relative.subcomplex s P 1).val_injective.eq_iff.symm

abbrev supportedOn (V : Set (level s P.right 0)) :=
  compacts (drop s P.right 0) (tip s P.right) V

variable {V : Set (level s P.right 0)} (e : V = (range (atLevel s P.hom 0))ᶜ)

include e in
theorem forget_vanishes (x : (supportedOn s P V).E i) :
    (forget (drop s P.right 0) (tip s P.right) V).f i x ∈ relativeVertex s P i := by
  apply (mem_vanishing_iff _ _).mpr
  exact (support_forget _ _ _).trans e.subset

def toRelativeVertex : supportedOn s P V ⟶ₖ (relativeVertex s P).cx :=
  (relativeVertex s P).lift (forget _ _ _) fun _ x => forget_vanishes s P e x

def toRelativeRows : supportedOn s P V ⟶ₖ Relative.invariant s P :=
  (relativeRows s P).lift (toRelativeVertex s P e) fun _ x =>
    (mem_relativeRows s P _).mpr
      ((fixed _ _).val_mem ((supported _ _ _).val x))

theorem toRelativeRows_bijective (i : ℤ) : Function.Bijective ((toRelativeRows s P e).f i) := by
  let A := fixed (drop s P.right 0) (tip s P.right)
  let B := supported (drop s P.right 0) (tip s P.right) V
  constructor
  · intro x y he
    exact forget_injective (drop s P.right 0) (tip s P.right) V i
      (congrArg ((relativeVertex s P).val (i := i))
        (congrArg ((relativeRows s P).val (i := i)) he))
  · intro x
    let a := (relativeRows s P).val x
    let b := A.sub _ ((mem_relativeRows s P a).mp ((relativeRows s P).val_mem x))
    have hb : b ∈ B i := by
      apply (mem_supported _ _ _ _).mpr
      exact ((mem_vanishing_iff _ _).mp ((relativeVertex s P).val_mem a)).trans e.symm.subset
    exact ⟨B.sub b hb, (relativeRows s P).val_ext ((relativeVertex s P).val_ext rfl)⟩

def supportedEquiv (a : ℤ) :
    (supportedOn s P V).H a ≃ₗ[ℚ] (Relative.invariant s P).H a :=
  LinearEquiv.ofBijective ((toRelativeRows s P e).H a).toRatLinearMap
    (Cx.Hom.qiso_of_bijective _ (toRelativeRows_bijective s P e) a)

end StackMHS.Betti.GermSum
