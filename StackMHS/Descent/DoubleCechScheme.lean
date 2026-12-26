module

public import StackMHS.Descent.DoubleCechBetti

/-!
# Two smooth or étale presentations of an SFT scheme

A surjective smooth (respectively étale) cover remains so over each
Čech power of the other cover. Thus each of the two row augmentations
is an isomorphism on singular cohomology. The transfers constructed
through these rectangles agree with the base comparison and satisfy
the cocycle relation.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

namespace StackMHS.Descent.DoubleCech

open CechBaseChange (nerve)

variable {T : Scheme.{0}} {A B D S : SFT T} {p : A ⟶ S} {q : B ⟶ S}
    (P : Family p q) (Q : Family q p)

theorem over_surjective (i : SimplexCategoryᵒᵖ) [Surjective q.hom] :
    Surjective (P.over i).hom :=
  MorphismProperty.of_isPullback (P := @Surjective)
    (SFT.isPullback_hom (P.cart i)).flip inferInstance

theorem over_smooth (i : SimplexCategoryᵒᵖ) [Smooth q.hom] :
    Smooth (P.over i).hom :=
  MorphismProperty.of_isPullback (P := @Smooth)
    (SFT.isPullback_hom (P.cart i)).flip inferInstance

theorem over_etale (i : SimplexCategoryᵒᵖ) [Etale q.hom] :
    Etale (P.over i).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (P.cart i)).flip inferInstance

variable (s : T.pt ℂ) (R : Type) [Ring R] (a : ℤ)

/-- The first projection is an isomorphism in cohomology whenever the
second cover q is a smooth surjection. -/
theorem bijective_fromFirst [Surjective q.hom] [Smooth q.hom] :
    Function.Bijective (fromFirst (SFT.anFunctor s) R a P) := by
  apply Bisimplicial.bijective_comparisonS
  intro i b
  let : Surjective (Arrow.mk (P.over (op ⦋i⦌))).hom.hom := over_surjective P _
  let : Smooth (Arrow.mk (P.over (op ⦋i⦌))).hom.hom := over_smooth P _
  exact SchemeDescent.bijective_of_smooth s R b _ (Arrow.mk (P.over (op ⦋i⦌))) (Iso.refl _)

/-- Ordinary Čech descent for the specified smooth cover. -/
theorem bijective_fromBase (p : A ⟶ S) [Surjective p.hom] [Smooth p.hom] :
    Function.Bijective (fromBase (SFT.anFunctor s) R a p) := by
  let : Surjective (Arrow.mk p).hom.hom := inferInstanceAs (Surjective p.hom)
  let : Smooth (Arrow.mk p).hom.hom := inferInstanceAs (Smooth p.hom)
  exact SchemeDescent.bijective_of_smooth s R a _ (Arrow.mk p) (Iso.refl _)

section Smooth

variable [Surjective p.hom] [Smooth p.hom] [Surjective q.hom] [Smooth q.hom]

/-- Transfer through the given representatives of the double Čech diagram. -/
def schemeTransfer :
    SimplicialBetti.HB s R (nerve q) a ≃ₗ[R] SimplicialBetti.HB s R (nerve p) a :=
  transfer P Q (SFT.anFunctor s) R a (bijective_fromFirst P s R a) (bijective_fromFirst Q s R a)

theorem schemeTransfer_fromBase (x : cohom R (S.pt s) a) :
    schemeTransfer P Q s R a (fromBase (SFT.anFunctor s) R a q x) =
      fromBase (SFT.anFunctor s) R a p x :=
  transfer_fromBase P Q (SFT.anFunctor s) R a (bijective_fromFirst P s R a)
    (bijective_fromFirst Q s R a) x

/-- Every simultaneous choice of representatives gives the same map. -/
theorem schemeTransfer_independent (P' : Family p q) (Q' : Family q p) :
    schemeTransfer P Q s R a = schemeTransfer P' Q' s R a :=
  transfer_independent P Q (SFT.anFunctor s) R a P' Q'
    (bijective_fromFirst P s R a) (bijective_fromFirst Q s R a)
    (bijective_fromFirst P' s R a) (bijective_fromFirst Q' s R a) (bijective_fromBase s R a q).2

/-- Cocycle for arbitrary representatives of the three double Čech diagrams. -/
theorem schemeTransfer_cocycle {r : D ⟶ S} [Surjective r.hom] [Smooth r.hom]
    (U : Family q r) (V : Family r q) (L : Family p r) (M : Family r p) :
    (schemeTransfer U V s R a).trans (schemeTransfer P Q s R a) =
      schemeTransfer L M s R a :=
  transfer_cocycle P Q (SFT.anFunctor s) R a U V L M
    (bijective_fromFirst P s R a) (bijective_fromFirst Q s R a)
    (bijective_fromFirst U s R a) (bijective_fromFirst V s R a)
    (bijective_fromFirst L s R a) (bijective_fromFirst M s R a) (bijective_fromBase s R a r).2

end Smooth

/-- Canonical comparison from the Čech nerve of q to that of p, through
both systems of base-changed covers. -/
abbrev compare (p : A ⟶ S) (q : B ⟶ S)
    [Surjective p.hom] [Smooth p.hom] [Surjective q.hom] [Smooth q.hom] :=
  schemeTransfer (canonical p q) (canonical q p) s R a

/-- The canonical Čech comparisons compose for three smooth surjections. -/
theorem compare_cocycle (p : A ⟶ S) (q : B ⟶ S) (r : D ⟶ S)
    [Surjective p.hom] [Smooth p.hom] [Surjective q.hom] [Smooth q.hom]
    [Surjective r.hom] [Smooth r.hom] :
    (compare s R a q r).trans (compare s R a p q) = compare s R a p r :=
  schemeTransfer_cocycle (canonical p q) (canonical q p) s R a
    (canonical q r) (canonical r q) (canonical p r) (canonical r p)

/-- The canonical comparison recovers pullback along any actual refinement. -/
theorem pullS_eq_compare (p : A ⟶ S) (q : B ⟶ S)
    [Surjective p.hom] [Smooth p.hom] [Surjective q.hom] [Smooth q.hom]
    (f : Arrow.mk p ⟶ Arrow.mk q) (e : f.right = 𝟙 S) :
    SimplicialBetti.pullB s R a (Arrow.mapCechNerve f) =
      (compare s R a p q).toLinearMap :=
  pullS_eq_transfer (canonical p q) (canonical q p) (SFT.anFunctor s) R a f e
    (bijective_fromFirst (canonical p q) s R a)
    (bijective_fromFirst (canonical q p) s R a) (bijective_fromBase s R a q).2

@[simp] theorem compare_self (p : A ⟶ S) [Surjective p.hom] [Smooth p.hom] :
    compare s R a p p = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (bijective_fromBase s R a p).2 y
  exact schemeTransfer_fromBase (canonical p p) (canonical p p) s R a x

@[simp] theorem compare_symm (p : A ⟶ S) (q : B ⟶ S)
    [Surjective p.hom] [Smooth p.hom] [Surjective q.hom] [Smooth q.hom] :
    (compare s R a p q).symm = compare s R a q p := by
  apply LinearEquiv.ext
  intro x
  apply (compare s R a p q).injective
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun ((compare_cocycle s R a p q p).trans (compare_self s R a p)).symm x

end StackMHS.Descent.DoubleCech
