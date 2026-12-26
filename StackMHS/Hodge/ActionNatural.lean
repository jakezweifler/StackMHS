module

public import StackMHS.Geometry.ActionMap
public import StackMHS.Hodge.ActionInvariants

/-!
# Naturality of the invariant description for finite quotients

The comparison on normalized action nerves commutes with restriction
along any homomorphism together with an equivariant map of schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent.SimplicialBetti

namespace StackMHS.ActionNerve

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {X Y : SchFT K}
    (a : G →* End X) (b : H →* End Y) (φ : G →* H) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

private theorem conjugateSquare {A B C D E F : MHSCat.{0}}
    (u : A ≅ B) (v : A ≅ C) (u' : D ≅ E) (v' : D ≅ F)
    (f : A ⟶ D) (g : B ⟶ E) (h : C ⟶ F)
    (e : f ≫ u'.hom = u.hom ≫ g) (d : v.hom ≫ h = f ≫ v'.hom) :
    (u.inv ≫ v.hom) ≫ h = g ≫ (u'.inv ≫ v'.hom) := by
  rw [Category.assoc, d]
  apply (cancel_epi u.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id_assoc]

@[reassoc] theorem totalIso_naturality :
    (totalIso s i H Y).hom ≫ (simplicialFunctor s i).map (homogeneousOfHom φ f).op =
      (schemeCohomology s i).map f.op ≫ (totalIso s i G X).hom := by
  let u : (schemeFunctor s i).obj (op X) ≅ (simplicialFunctor s i).obj (op (homogeneous G X)) :=
    splitDescentIso s i (augmented G X) (extra G X)
  let v : (schemeFunctor s i).obj (op Y) ≅ (simplicialFunctor s i).obj (op (homogeneous H Y)) :=
    splitDescentIso s i (augmented H Y) (extra H Y)
  have h : v.hom ≫ (simplicialFunctor s i).map (homogeneousOfHom φ f).op =
      (schemeFunctor s i).map f.op ≫ u.hom :=
    splitDescentIso_natural s i (augmentedMap φ f) (extra G X) (extra H Y)
  exact conjugateSquare (singleIso s i Y) v (singleIso s i X) u _ _ _
    (singleIso_natural s i f) h

/-- The square of underlying pullbacks commutes in the category of MHS. -/
theorem pull_square :
    (simplicialFunctor s i).map (map a b φ f e).op ≫
      (simplicialFunctor s i).map (quotient a).op ≫ (totalIso s i G X).inv =
    (simplicialFunctor s i).map (quotient b).op ≫ (totalIso s i H Y).inv ≫
      (schemeCohomology s i).map f.op := by
  apply (cancel_mono (totalIso s i G X).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← totalIso_naturality s i φ f, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, quotient_map]

theorem pull_naturality (x : HB (Sp.pt s) ℚ (nerve b) i) :
    pull s i a (simplicialPull s i (map a b φ f e) x) =
      singularPull s i f (pull s i b x) :=
  congrArg (fun k => MHSCat.hom k x) (pull_square s i a b φ f e)

omit [Finite G] in
include e in
theorem invariant_range :
    LinearMap.range ((singularPull s i f).comp
      (singularAction_isSub s i b).inclusion).toLinearMap ≤
      (singularAction s i a).invariants := by
  rintro _ ⟨x, rfl⟩
  rw [singularAction_mem]
  intro g
  change singularPull s i (a g).asHom (singularPull s i f x.val) =
    singularPull s i f x.val
  have h := (singularAction_mem s i b _).mp x.property (φ g)
  have w := congrArg (fun k => singularPull s i k) (e g)
  simp only [singularPull_comp] at w
  exact (congrArg (fun k => k x.val) w).trans (congrArg (singularPull s i f) h)

/-- Pullback on the invariant substructures, including change of group. -/
def invariantPull (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    MHS.Hom (singularInvariants s i b) (singularInvariants s i a) :=
  ((singularPull s i f).comp (singularAction_isSub s i b).inclusion).liftSub
    (singularAction_isSub s i a) (invariant_range s i a b φ f e)

@[reassoc] theorem quotientIso_naturality :
    (simplicialFunctor s i).map (map a b φ f e).op ≫ (quotientIso s i a).hom =
      (quotientIso s i b).hom ≫ MHSCat.ofHom (invariantPull s i a b φ f e) := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (pull_naturality s i a b φ f e x)

end StackMHS.ActionNerve
