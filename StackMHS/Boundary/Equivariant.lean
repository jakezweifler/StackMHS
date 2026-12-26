module

public import StackMHS.Boundary.LabelAction
public import StackMHS.Boundary.StrataNaturality
public import StackMHS.Hodge.CompactAction

/-!
# Finite equivariant boundary comparison in weight zero

Consider a smooth quasi-projective compactification with a finite group
action extending the action on the open scheme, and a closed cover of the
boundary permuted by the action. Assume that intersections of nonempty
collections of pieces are smooth. The reduced cohomology of the signed
coinvariant complex is canonically the W₀ part of the invariant compact
support classes.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS

section FixedWeight

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  (ρ : Representation ℚ G V) (σ : Representation ℚ G W)
  {M : MHS W} (hσ : M.IsSub σ.invariants) {i : ℤ}
  (e : V ≃ₗ[ℚ] M.W i) (he : ∀ g x, (e (ρ g x)).val = σ g (e x).val)

/-- Restrict an equivariant weight comparison to the invariant substructures. -/
def MHS.fixedWeightEquiv : ρ.invariants ≃ₗ[ℚ] hσ.sub.W i where
  toFun x := ⟨⟨(e x.val).val, fun g => (he g x.val).symm.trans
    (congrArg (fun z => (e z).val) (x.property g))⟩, (e x.val).property⟩
  invFun y :=
    let z : M.W i := ⟨y.val.val, y.property⟩
    ⟨e.symm z, fun g => by
      apply e.injective
      apply Subtype.ext
      rw [he, LinearEquiv.apply_symm_apply]
      exact y.val.property g⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (Subtype.ext (congrArg (fun z : M.W i => z.val)
    (e.apply_symm_apply ⟨y.val.val, y.property⟩)))
  map_add' x y := Subtype.ext (Subtype.ext (congrArg (fun z : M.W i => z.val) (map_add e x.val y.val)))
  map_smul' r x := Subtype.ext (Subtype.ext (congrArg (fun z : M.W i => z.val) (map_smul e r x.val)))

@[simp] theorem MHS.fixedWeightEquiv_apply (x : ρ.invariants) :
    (MHS.fixedWeightEquiv ρ σ hσ e he x).val.val = (e x.val).val := rfl

end FixedWeight

namespace Boundary

variable {G K : Type} [Group G] [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)

namespace Compactified

/-- Proper action on the canonical compact-support model, with existence
of a compactification witnessed by A. -/
abbrev supportAction (i : ℤ) : Representation ℚ G (supports s A i) :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  compactAction s i a

variable [Finite G]

theorem supportAction_isSub (i : ℤ) :
    (supports s A i).str.IsSub (supportAction s A a i).invariants :=
  let : Nonempty (Compactification U) := ⟨A⟩
  compactAction_isSub s i a

/-- Invariant compact-support MHS. -/
abbrev fixedSupports (i : ℤ) := MHSCat.of (supportAction_isSub s A a i).sub

/-- Invariant ordinary MHS. -/
abbrev fixedOrdinary (i : ℤ) := MHSCat.of (singularInvariants s i a)

/-- Compact supports remain of nonnegative weights after taking invariants. -/
theorem fixed_nonnegative (i w : ℤ) (hw : w < 0) : (fixedSupports s A a i).str.W w = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  exact Subtype.ext ((nonnegative s A i w hw).le (show x.val ∈ (supports s A i).str.W w from hx))

end Compactified

namespace ClosedFamily.LabelAction

open Compactified (supports supportAction supportAction_isSub fixedSupports)

variable {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
  (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

attribute [local instance] action_isProper

include e in
/-- Equivariance on signed cohomology follows from proper functoriality. -/
theorem weight_equivariant (k : ℤ) (hk : -1 ≤ k) (g : G)
    (x : reducedCohomology (D.strata (Sp.pt s) A.inclusion).chains k hk) :
    (D.strataWeightZeroEquiv s A sm k hk
      (GroupComplex.cohomology (b.onChains (Sp.pt s)) (augmentedDegree k hk) g x)).val =
    supportAction s A a (k + 1) g (D.strataWeightZeroEquiv s A sm k hk x).val :=
  congrArg Subtype.val ((b.atElement g⁻¹).toMap.strata_naturality s (a g⁻¹).asHom (e g⁻¹)
    sm sm k hk x)

variable [Finite G]

/-- W₀ of the invariant compact-support MHS is the reduced cohomology
of the signed complex of group coinvariants. -/
def quotientWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (b.quotientChains (Sp.pt s)) k hk ≃ₗ[ℚ]
      (fixedSupports s A a (k + 1)).str.W 0 :=
  (b.quotientCohomology (Sp.pt s) k hk).trans
    (MHS.fixedWeightEquiv _ _ (supportAction_isSub s A a (k + 1))
      (D.strataWeightZeroEquiv s A sm k hk) (b.weight_equivariant s A a e sm k hk))

/-- On actual classes the comparison first pulls back along the projection
to coinvariants, then applies the original comparison. -/
@[simp] theorem quotientWeightZeroEquiv_apply (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (b.quotientChains (Sp.pt s)) k hk) :
    (b.quotientWeightZeroEquiv s A a e sm k hk x).val.val =
      (D.strataWeightZeroEquiv s A sm k hk
        (homologyMap (dualComplexMap (GroupComplex.projection (b.onChains (Sp.pt s))))
          (augmentedDegree k hk) x)).val := rfl

end ClosedFamily.LabelAction

end Boundary

end StackMHS
