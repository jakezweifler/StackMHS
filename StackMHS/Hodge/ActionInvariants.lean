module

public import StackMHS.Geometry.ActionSplit
public import StackMHS.Hodge.ActionDescent
public import StackMHS.Hodge.Factor

/-!
# Mixed Hodge structures for finite group actions

For any finite group acting on a separated finite-type scheme, cohomology
of the simplicial action nerve is canonically isomorphic, as an MHS, to
the invariant part of the ordinary singular cohomology of the scheme.
No assumption on the stabilizers or on smoothness is needed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent.SimplicialBetti

namespace StackMHS.ActionNerve

variable {G : Type} [Group G] [Finite G] {K : Type} [Field K] (s : K →+* ℂ)
    (i : ℤ) {X : SchFT K} (a : G →* End X)

/-- The cohomology of the homogeneous diagram identifies with that of X. -/
def totalIso (G : Type) [Group G] [Finite G] (X : SchFT K) :
    (schemeCohomology s i).obj (op X) ≅ (simplicialFunctor s i).obj (op (homogeneous G X)) :=
  (singleIso s i X).symm ≪≫ splitDescentIso s i (augmented G X) (extra G X)

private theorem conjugate {A B C : MHSCat.{0}} (u : A ≅ B) (v : A ≅ C)
    (f : A ⟶ A) (g : B ⟶ B) (h : C ⟶ C)
    (e : f ≫ u.hom = u.hom ≫ g) (d : v.hom ≫ h = f ≫ v.hom) :
    (u.inv ≫ v.hom) ≫ h = g ≫ u.inv ≫ v.hom := by
  rw [Category.assoc, d]
  apply (cancel_epi u.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id_assoc]

/-- This comparison intertwines the action on X and the deck action. -/
@[reassoc] theorem totalIso_equivariant (g : G) :
    (totalIso s i G X).hom ≫ (simplicialFunctor s i).map (deck a g).op =
      (schemeCohomology s i).map (a g).asHom.op ≫ (totalIso s i G X).hom := by
  let e := splitDescentIso s i (augmented G X) (extra G X)
  have h : e.hom ≫ (simplicialFunctor s i).map (deck a g).op =
      (schemeFunctor s i).map (a g).asHom.op ≫ e.hom :=
    splitDescentIso_natural s i (augmentedDeck a g) (extra G X) (extra G X)
  exact conjugate (singleIso s i X) e _ _ _ (singleIso_natural s i (a g).asHom) h

/-- Pull back to the homogeneous diagram and remove its contractible factor. -/
def pull : MHS.Hom (simplicialMHS s i (nerve a)) (schemeMHS s i X) :=
  MHSCat.hom ((simplicialFunctor s i).map (quotient a).op ≫ (totalIso s i G X).inv)

theorem pull_total (x : HB (Sp.pt s) ℚ (nerve a) i) :
    MHSCat.hom (totalIso s i G X).hom (pull s i a x) =
      (orbit a).restriction (simplicialFunctor s i) x := by
  change MHSCat.hom (((simplicialFunctor s i).map (quotient a).op ≫
    (totalIso s i G X).inv) ≫ (totalIso s i G X).hom) x = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem pull_injective : Function.Injective (pull s i a).toLinearMap := by
  intro x y h
  apply (descends s i a).inj
  rw [← pull_total, ← pull_total]
  exact congrArg (MHSCat.hom (totalIso s i G X).hom) h

theorem total_mem (x : (schemeCohomology s i).obj (op X)) :
    MHSCat.hom (totalIso s i G X).hom x ∈ ((orbit a).action (simplicialFunctor s i)).invariants ↔
      x ∈ (singularAction s i a).invariants := by
  have hi := ((MHSCat.isIso_iff_bijective (totalIso s i G X).hom).mp (by infer_instance)).1
  constructor
  · intro h g
    apply hi
    change MHSCat.hom ((schemeCohomology s i).map (a g⁻¹).asHom.op ≫
      (totalIso s i G X).hom) x = _
    rw [← totalIso_equivariant]
    exact h g
  · intro h g
    change MHSCat.hom ((totalIso s i G X).hom ≫
      (simplicialFunctor s i).map (deck a g⁻¹).op) x = _
    rw [totalIso_equivariant]
    exact congrArg (MHSCat.hom (totalIso s i G X).hom) (h g)

theorem pull_range : LinearMap.range (pull s i a).toLinearMap =
    (singularAction s i a).invariants := by
  ext x
  refine Iff.trans ?_ (total_mem s i a x)
  constructor
  · rintro ⟨y, rfl⟩
    rw [pull_total]
    exact (orbit a).invariant (simplicialFunctor s i) y
  · intro h
    obtain ⟨y, hy⟩ := (descends s i a).lift _ h
    refine ⟨y, ?_⟩
    apply ((MHSCat.isIso_iff_bijective (totalIso s i G X).hom).mp (by infer_instance)).1
    exact (pull_total s i a y).trans hy

def toInvariants : MHS.Hom (simplicialMHS s i (nerve a)) (singularInvariants s i a) :=
  (pull s i a).liftSub (singularAction_isSub s i a) (pull_range s i a).le

theorem bijective : Function.Bijective (toInvariants s i a).toLinearMap := by
  constructor
  · intro x y h
    exact pull_injective s i a (congrArg Subtype.val h)
  · intro x
    obtain ⟨y, hy⟩ := (pull_range s i a).ge x.property
    exact ⟨y, Subtype.ext hy⟩

/-- Rational cohomology of the action nerve is the invariant sub-MHS. -/
def quotientIso : MHSCat.of (simplicialMHS s i (nerve a)) ≅ MHSCat.of (singularInvariants s i a) :=
  letI := MHSCat.isIso_of_bijective (MHSCat.ofHom (toInvariants s i a)) (bijective s i a)
  asIso (MHSCat.ofHom (toInvariants s i a))

@[simp] theorem quotientIso_hom :
    (quotientIso s i a).hom = MHSCat.ofHom (toInvariants s i a) := rfl

end StackMHS.ActionNerve
