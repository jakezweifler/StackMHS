module

public import StackMHS.Boundary.RelativeAction
public import StackMHS.Hodge.EquivariantCompactSupport

/-!
# Compact supports of a finite action nerve via a relative simplicial pair

A finite action on a compactifiable scheme admits an equivariant
compactification. Take relative cohomology of the normalized action
nerves of the ambient scheme and its reduced boundary. This is canonically
the invariant substructure of scheme compact supports, independently of
the equivariant compactification.

This result concerns the simplicial presentation and the convention for
compact supports via proper pairs. A comparison with intrinsic cohomology
of a quotient stack or a cochain theory using topological supports is
a separate question.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.ActionNerve

namespace StackMHS.Compactification.Action

variable {K G : Type} [Field K] [Group G] [Finite G] (s : K →+* ℂ) (i : ℤ)
    {U : SchFT K} {A B C : Compactification U} {a : G →* End U} (r : Action A a)

/-- The actual map of normalized simplicial schemes for the boundary inclusion. -/
abbrev nervePair : SimplicialPair.Pair K :=
  Arrow.mk (ActionNerve.map r.boundary r.ambient (MonoidHom.id G) A.inclusion r.boundary_comm)

/-- Geometric MHS on cohomology of the relative action nerve. -/
abbrev nerveSupports : MHSCat.{0} :=
  (SimplicialPair.cohomology s i).obj (op r.nervePair)

abbrev supportOrbit := relativeOrbit r.boundary r.ambient A.inclusion r.boundary_comm

variable [Nonempty (Compactification U)]

/-- Pull compactly supported scheme classes to the pair of homogeneous resolutions. -/
def totalSupportIso :
    compactSupport s i U ≅ (SimplicialPair.cohomology s i).obj (op r.supportOrbit.total) :=
  compactSupportIso s i U A ≪≫ relativeTotalIso s i G A.inclusion

attribute [local instance] action_isProper

@[reassoc] theorem totalSupportIso_equivariant (g : G) :
    (r.totalSupportIso s i).hom ≫ (SimplicialPair.cohomology s i).map
      (r.supportOrbit.act g).asHom.op =
    properPull s i (a g).asHom ≫ (r.totalSupportIso s i).hom := by
  let p := compactSupportIso s i U A
  let q := relativeTotalIso s i G A.inclusion
  let t : A.supported s i ⟶ A.supported s i :=
    MHSCat.ofHom (relativePull s i A.inclusion A.inclusion (r.ambient g).asHom
      (r.boundary g).asHom (r.boundary_comm g))
  have h : properPull s i (a g).asHom ≫ p.hom = p.hom ≫ t :=
    r.support_equivariant s i g
  have k : q.hom ≫ (SimplicialPair.cohomology s i).map (r.supportOrbit.act g).asHom.op =
      t ≫ q.hom :=
    relativeTotalIso_equivariant s i r.boundary r.ambient A.inclusion r.boundary_comm g
  exact (Category.assoc _ _ _).trans
    ((congrArg (p.hom ≫ ·) k).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q.hom) h.symm).trans (Category.assoc _ _ _))))

theorem support_equivariant_apply (g : G) (x : compactSupport s i U) :
    MHSCat.hom (r.totalSupportIso s i).hom (compactAction s i a g x) =
      r.supportOrbit.action (SimplicialPair.cohomology s i) g
        (MHSCat.hom (r.totalSupportIso s i).hom x) :=
  congrArg (fun f => MHSCat.hom f x) (r.totalSupportIso_equivariant s i g⁻¹).symm

/-- Invariants and the cohomology of the compactified simplicial pair coincide. -/
def nerveSupportIso : r.nerveSupports s i ≅ MHSCat.of (compactInvariants s i a) :=
  OrbitMap.modelIso (r.totalSupportIso s i) (compactAction s i a)
    (compactAction_isSub s i a)
    (relative_descends s i r.boundary r.ambient A.inclusion r.boundary_comm)
    (r.support_equivariant_apply s i)

@[reassoc] theorem nerveSupportIso_hom :
    (r.nerveSupportIso s i).hom ≫ MHSCat.ofHom (compactAction_isSub s i a).inclusion ≫
      (r.totalSupportIso s i).hom =
    (SimplicialPair.cohomology s i).map r.supportOrbit.p.op :=
  OrbitMap.modelIso_hom (r.totalSupportIso s i)
    (relative_descends s i r.boundary r.ambient A.inclusion r.boundary_comm)
    (compactAction s i a) (r.support_equivariant_apply s i) (compactAction_isSub s i a)

/-- Independence of the chosen equivariant compactification. -/
def compare (t : Action B a) : r.nerveSupports s i ≅ t.nerveSupports s i :=
  r.nerveSupportIso s i ≪≫ (t.nerveSupportIso s i).symm

@[simp] theorem compare_refl : r.compare s i r = Iso.refl _ := by
  ext1
  simp [compare]

@[simp] theorem compare_trans (t : Action B a) (w : Action C a) :
    r.compare s i t ≪≫ t.compare s i w = r.compare s i w := by
  ext1
  simp [compare]

end StackMHS.Compactification.Action

namespace StackMHS.ActionNerve

variable {K G : Type} [Field K] [Group G] [Finite G] (s : K →+* ℂ) (i : ℤ)
    {U : SchFT K} [Nonempty (Compactification U)] (a : G →* End U)

/-- Use any starting compactification and refine it equivariantly. -/
def chosenAction := (Classical.arbitrary (Compactification U)).refinementAction a

/-- A relative action nerve model exists for every such finite action. -/
abbrev compactlySupported : MHSCat.{0} := (chosenAction a).nerveSupports s i

def compactlySupportedIso : compactlySupported s i a ≅ MHSCat.of (compactInvariants s i a) :=
  (chosenAction a).nerveSupportIso s i

/-- Comparison with any prescribed equivariant compactification. -/
def compactificationIso {A : Compactification U} (r : A.Action a) :
    compactlySupported s i a ≅ r.nerveSupports s i :=
  (chosenAction a).compare s i r

end StackMHS.ActionNerve
