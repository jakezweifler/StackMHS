module

public import StackMHS.Geometry.ActionGroupoidMapPair
public import StackMHS.Hodge.PresentationPair
public import StackMHS.Hodge.FiniteActionMap
public import StackMHS.Boundary.RelativeLocalization

/-!
# Relative cohomology of finite action groupoid presentations

For a compactifiable scheme with a finite group action we take the
cohomology of the pair of Stacks groupoid nerves attached to a stable
compactification. We compare it to the normalized simplicial model,
to invariant compact supports on the scheme, and to compatible changes
of presentation of the pair. The comparison respects proper maps.

These are properties of compatible presentations. No comparison with
an intrinsic theory of compact supports on stacks is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti StackMHS.FiniteAction
open scoped StackMHS.Compactification.Extension

namespace StackMHS.Compactification.Action

variable {G H K : Type} [Group G] [Finite G] [Group H] [Finite H] [Field K]
    (s : K →+* ℂ) (i : ℤ) {U V : SchFT K} {A : Compactification U}
    {B : Compactification V} {a : G →* End U} {b : H →* End V}
    (r : Action A a) (t : Action B b)

/-- The two simplicial models of the compactifying pair. -/
abbrev groupoidPairIso :
    r.nervePair ≅ (Presentation.Pair.nerves (Sp K)).obj r.presentationPair :=
  pairNerveIso r.boundary r.ambient A.inclusion r.boundary_comm

abbrev groupoidSupports := Presentation.Pair.cohomology s i r.presentationPair

/-- Relative cohomology of the Stacks groupoid nerves coincides with
that of their normalized models. -/
def groupoidSupportIso : r.groupoidSupports s i ≅ r.nerveSupports s i :=
  (SimplicialPair.cohomology s i).mapIso r.groupoidPairIso.op

variable (φ : G →* H) {f : U ⟶ V} [IsProper f.hom] (l : Extension A B f)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

@[reassoc] theorem groupoidPairIso_naturality :
    r.nervePairMap t φ l e ≫ t.groupoidPairIso.hom =
      r.groupoidPairIso.hom ≫ (Presentation.Pair.nerves _).map
        (r.presentationPairMap t φ l e) :=
  Arrow.hom_ext _ _
    (nerveIso_natural r.boundary t.boundary φ l.boundaryMap (r.boundaryMap_comm t φ l e))
    (nerveIso_natural r.ambient t.ambient φ l.map (r.ambient_comm t φ l e))

@[reassoc] theorem groupoidSupportIso_naturality :
    (Presentation.Pair.relative s i).map (r.presentationPairMap t φ l e).op ≫
        (r.groupoidSupportIso s i).hom =
      (t.groupoidSupportIso s i).hom ≫
        (SimplicialPair.cohomology s i).map (r.nervePairMap t φ l e).op :=
  FiniteDescent.pull_square (SimplicialPair.cohomology s i)
    (r.groupoidPairIso_naturality t φ l e).symm

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

def groupoidFixedIso : r.groupoidSupports s i ≅ MHSCat.of (compactInvariants s i a) :=
  r.groupoidSupportIso s i ≪≫ r.nerveSupportIso s i

@[reassoc] theorem groupoidFixedIso_naturality :
    (Presentation.Pair.relative s i).map (r.presentationPairMap t φ l e).op ≫
        (r.groupoidFixedIso s i).hom =
      (t.groupoidFixedIso s i).hom ≫ invariantProperPull s i a b φ f e := by
  rw [groupoidFixedIso, groupoidFixedIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, r.groupoidSupportIso_naturality, Category.assoc,
    r.nerveSupportIso_naturality, Category.assoc]

/-- Any specified isomorphism in the localized category of presentation
pairs gives an invariant model for relative cohomology of that pair. -/
def viaPresentationPair {P : Presentation.Pair (Sp K)}
    (u : (Presentation.Pair.project _).obj r.presentationPair ≅
      (Presentation.Pair.project _).obj P) :
    Presentation.Pair.cohomology s i P ≅ MHSCat.of (compactInvariants s i a) :=
  Presentation.Pair.compare s i u ≪≫ r.groupoidFixedIso s i

theorem viaPresentationPair_trans {P Q : Presentation.Pair (Sp K)}
    (u : (Presentation.Pair.project _).obj r.presentationPair ≅
      (Presentation.Pair.project _).obj P)
    (v : (Presentation.Pair.project _).obj P ≅ (Presentation.Pair.project _).obj Q) :
    r.viaPresentationPair s i (u ≪≫ v) = Presentation.Pair.compare s i v ≪≫
      r.viaPresentationPair s i u := by
  unfold viaPresentationPair
  rw [Presentation.Pair.compare_trans]
  exact Iso.trans_assoc _ _ _

theorem viaPresentationPair_naturality {P Q : Presentation.Pair (Sp K)}
    (u : (Presentation.Pair.project _).obj r.presentationPair ≅
      (Presentation.Pair.project _).obj P)
    (v : (Presentation.Pair.project _).obj t.presentationPair ≅
      (Presentation.Pair.project _).obj Q)
    (w : (Presentation.Pair.project _).obj P ⟶ (Presentation.Pair.project _).obj Q)
    (h : u.hom ≫ w =
      (Presentation.Pair.project _).map (r.presentationPairMap t φ l e) ≫ v.hom) :
    Presentation.Pair.pullback s i w ≫ (r.viaPresentationPair s i u).hom =
      (t.viaPresentationPair s i v).hom ≫ invariantProperPull s i a b φ f e := by
  have k : Presentation.Pair.pullback s i w ≫ (Presentation.Pair.compare s i u).hom =
      (Presentation.Pair.compare s i v).hom ≫
        (Presentation.Pair.relative s i).map (r.presentationPairMap t φ l e).op := by
    have hw := congrArg (Presentation.Pair.pullback s i) h
    rw [Presentation.Pair.pullback_comp, Presentation.Pair.pullback_comp,
      Presentation.Pair.pullback_project] at hw
    exact hw
  rw [viaPresentationPair, viaPresentationPair, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, k, Category.assoc, r.groupoidFixedIso_naturality, Category.assoc]

end StackMHS.Compactification.Action

namespace StackMHS.FiniteAction

variable {K G H : Type} [Field K] [Group G] [Finite G] [Group H] [Finite H]
    (s : K →+* ℂ) (i : ℤ) {U V : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    (a : G →* End U) (b : H →* End V)

/-- A compactly supported model built from a pair of actual Stacks
groupoid presentations. -/
abbrev compactlySupported : MHSCat.{0} := (ActionNerve.chosenAction a).groupoidSupports s i

abbrev compactlySupportedIso : compactlySupported s i a ≅ ActionNerve.compactlySupported s i a :=
  (ActionNerve.chosenAction a).groupoidSupportIso s i

abbrev invariantSupportIso : compactlySupported s i a ≅ MHSCat.of (compactInvariants s i a) :=
  (ActionNerve.chosenAction a).groupoidFixedIso s i

def compactificationIso {A : Compactification U} (r : A.Action a) :
    compactlySupported s i a ≅ r.groupoidSupports s i :=
  invariantSupportIso s i a ≪≫ (r.groupoidFixedIso s i).symm

variable (φ : G →* H) (f : U ⟶ V) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

def supportPull (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    compactlySupported s i b ⟶ compactlySupported s i a :=
  (invariantSupportIso s i b).hom ≫ invariantProperPull s i a b φ f e ≫
    (invariantSupportIso s i a).inv

@[reassoc] theorem supportPull_invariants :
    supportPull s i a b φ f e ≫ (invariantSupportIso s i a).hom =
      (invariantSupportIso s i b).hom ≫ invariantProperPull s i a b φ f e := by
  rw [supportPull, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem supportPull_normalized :
    supportPull s i a b φ f e ≫ (compactlySupportedIso s i a).hom =
      (compactlySupportedIso s i b).hom ≫ ActionNerve.supportPull s i a b φ f e := by
  apply (cancel_mono (ActionNerve.compactlySupportedIso s i a).hom).mp
  rw [Category.assoc, Category.assoc (compactlySupportedIso s i b).hom,
    ActionNerve.supportPull_invariants, ← Category.assoc (compactlySupportedIso s i b).hom]
  exact supportPull_invariants s i a b φ f e

@[reassoc] theorem supportPull_model {A : Compactification U} {B : Compactification V}
    (r : A.Action a) (t : B.Action b) (l : Compactification.Extension A B f) :
    supportPull s i a b φ f e ≫ (compactificationIso s i a r).hom =
      (compactificationIso s i b t).hom ≫
        (Presentation.Pair.relative s i).map (r.presentationPairMap t φ l e).op := by
  apply (cancel_mono (r.groupoidFixedIso s i).hom).mp
  rw [Category.assoc, Category.assoc, r.groupoidFixedIso_naturality]
  change supportPull s i a b φ f e ≫
      ((invariantSupportIso s i a).hom ≫ (r.groupoidFixedIso s i).inv) ≫
        (r.groupoidFixedIso s i).hom =
    ((invariantSupportIso s i b).hom ≫ (t.groupoidFixedIso s i).inv) ≫
      (t.groupoidFixedIso s i).hom ≫ _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc,
    supportPull_invariants]

/-- Realize the comparison by an actual square of Stacks homomorphisms
after replacing the compactification of the source. -/
theorem supportPull_realized {B : Compactification V}
    (A : Compactification U) (t : B.Action b) :
    ∃ (R : Compactification U) (_ : R ⟶ A) (r : R.Action a)
      (l : Compactification.Extension R B f),
      supportPull s i a b φ f e ≫ (compactificationIso s i a r).hom =
        (compactificationIso s i b t).hom ≫
          (Presentation.Pair.relative s i).map (r.presentationPairMap t φ l e).op := by
  obtain ⟨R, ⟨m⟩, ⟨r⟩, ⟨l⟩⟩ := A.exists_equivariant_extension a B f
  exact ⟨R, m, r, l, supportPull_model s i a b φ f e r t l⟩

/-- Forget compact supports, with target the ordinary Stacks groupoid nerve. -/
def forgetCompact :
    compactlySupported s i a ⟶ GroupoidBetti.cohomology s i (groupoid a) :=
  (invariantSupportIso s i a).hom ≫ invariantForget s i a ≫ (invariantsIso s i a).inv

@[reassoc] theorem forgetCompact_invariants :
    forgetCompact s i a ≫ (invariantsIso s i a).hom =
      (invariantSupportIso s i a).hom ≫ invariantForget s i a := by
  rw [forgetCompact, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual map of action groupoids is compatible with the simplicial
proper pullback after forgetting supports. -/
@[reassoc] theorem forgetCompact_naturality :
    supportPull s i a b φ f e ≫ forgetCompact s i a =
      forgetCompact s i b ≫ GroupoidBetti.pull s i (hom a b φ f e) := by
  apply (cancel_mono (invariantsIso s i a).hom).mp
  rw [Category.assoc, forgetCompact_invariants, ← Category.assoc, supportPull_invariants,
    Category.assoc, ActionNerve.invariantForget_naturality, Category.assoc (forgetCompact s i b),
    invariantsIso_naturality, forgetCompact_invariants_assoc]

theorem forgetCompact_proper [IsProper U.π] : IsIso (forgetCompact s i a) := by
  have := invariantForget_proper s i a
  unfold forgetCompact
  infer_instance

def properIso [IsProper U.π] :
    compactlySupported s i a ≅ GroupoidBetti.cohomology s i (groupoid a) :=
  letI := forgetCompact_proper s i a
  asIso (forgetCompact s i a)

end StackMHS.FiniteAction
