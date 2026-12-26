module

public import StackMHS.Hodge.CompactSupportProper

/-!
# Proper pullback on compactly supported cohomology

Close the graph of a proper map to obtain an extension after refining
the source. Properness makes the square on open parts Cartesian. Thus the
extension acts on relative cohomology. Comparison with a common refinement
removes the choices. This gives contravariant functoriality and compatibility
with ordinary cohomology in the category of rational mixed Hodge structures.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS

open Betti Compactification
open scoped Compactification.Extension

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V W : SchFT K} {g : U ⟶ V} {k : V ⟶ W}

namespace Compactification.Extension

variable {A A' : Compactification U} {B B' : Compactification V} {C : Compactification W}
    [IsProper g.hom] [IsProper k.hom]

/-- The pullback on a particular pair of models. -/
def pull (l : Extension A B g) : B.supported s i ⟶ A.supported s i :=
  (relativeFunctor s i).map (X := op (Arrow.mk B.inclusion))
    (Y := op (Arrow.mk A.inclusion)) l.pair.op

theorem pull_pre (a : A' ⟶ A) (l : Extension A B g) :
    (l.pre a).pull s i = l.pull s i ≫ (pullIso s i a).hom := by
  have e : (l.pre a).pair = (pairFunctor U).map a ≫ l.pair := pair_ext rfl
  unfold pull
  rw [e]
  exact (relativeFunctor s i).map_comp l.pair.op ((pairFunctor U).map a).op

theorem pull_post (l : Extension A B g) (b : B ⟶ B') :
    (l.post b).pull s i = (pullIso s i b).hom ≫ l.pull s i := by
  have e : (l.post b).pair = l.pair ≫ (pairFunctor V).map b := pair_ext rfl
  unfold pull
  rw [e]
  exact (relativeFunctor s i).map_comp ((pairFunctor V).map b).op l.pair.op

theorem pull_comp (l : Extension A B g) (r : Extension B C k) :
    (l.comp r).pull s i = r.pull s i ≫ l.pull s i := by
  unfold pull
  rw [l.pair_comp]
  exact (relativeFunctor s i).map_comp r.pair.op l.pair.op

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification W)]

/-- Pullback transported to the chosen models. -/
def pullBy (l : Extension A B g) : compactSupport s i V ⟶ compactSupport s i U :=
  (compactSupportIso s i V B).hom ≫ l.pull s i ≫ (compactSupportIso s i U A).inv

theorem pullBy_pre (a : A' ⟶ A) (l : Extension A B g) :
    (l.pre a).pullBy s i = l.pullBy s i := by
  rw [pullBy, pullBy, pull_pre, ← compactSupportIso_natural s i U a]
  simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

theorem pullBy_post (l : Extension A B g) (b : B ⟶ B') :
    (l.post b).pullBy s i = l.pullBy s i := by
  rw [pullBy, pullBy, pull_post, ← compactSupportIso_natural s i V b]
  simp only [Iso.trans_hom, Category.assoc]

theorem pullBy_comp (l : Extension A B g) (r : Extension B C k) :
    (l.comp r).pullBy s i = r.pullBy s i ≫ l.pullBy s i := by
  simp only [pullBy, pull_comp, Category.assoc, Iso.inv_hom_id_assoc]

theorem pullBy_source (l : Extension A B g) (r : Extension A' B g) :
    l.pullBy s i = r.pullBy s i := by
  rw [← pullBy_pre s i (first A A') l, ← pullBy_pre s i (second A A') r,
    Subsingleton.elim (l.pre (first A A')) (r.pre (second A A'))]

/-- Compare any two extensions by closing the graph over a common target. -/
theorem pullBy_unique (l : Extension A B g) (r : Extension A' B' g) :
    l.pullBy s i = r.pullBy s i := by
  let m := graphSecond A (common B B') g
  rw [pullBy_source s i l (m.post (first B B')), pullBy_source s i r (m.post (second B B')),
    pullBy_post, pullBy_post]

end Compactification.Extension

namespace Betti

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification W)]

/-- Proper pullback defined using the graph closure, independent of the models. -/
def properPull (g : U ⟶ V) [IsProper g.hom] :
    compactSupport s i V ⟶ compactSupport s i U :=
  (graphSecond (Classical.arbitrary _) (Classical.arbitrary _) g).pullBy s i

theorem properPull_eq [IsProper g.hom] {A : Compactification U} {B : Compactification V}
    (l : Extension A B g) : properPull s i g = l.pullBy s i :=
  Extension.pullBy_unique s i _ _

@[reassoc] theorem properPull_model [IsProper g.hom]
    {A : Compactification U} {B : Compactification V} (l : Extension A B g) :
    properPull s i g ≫ (compactSupportIso s i U A).hom =
      (compactSupportIso s i V B).hom ≫ l.pull s i := by
  rw [properPull_eq s i l, Extension.pullBy]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem properPull_id (U : SchFT K) [Nonempty (Compactification U)] :
    properPull s i (𝟙 U) = 𝟙 _ := by
  let A := Classical.arbitrary (Compactification U)
  let l := (𝟙 A : A ⟶ A).extension
  have h : l.pull s i = (pullIso s i (𝟙 A)).hom := rfl
  rw [properPull_eq s i l, Extension.pullBy, h, pullIso_id]
  simp only [Iso.refl_hom, Category.id_comp, Iso.hom_inv_id]

theorem properPull_comp (g : U ⟶ V) (k : V ⟶ W) [IsProper g.hom] [IsProper k.hom] :
    properPull s i (g ≫ k) = properPull s i k ≫ properPull s i g := by
  let B := Classical.arbitrary (Compactification V)
  let C := Classical.arbitrary (Compactification W)
  let r := graphSecond B C k
  let l := graphSecond (Classical.arbitrary _) (graphClosure B C k) g
  rw [properPull_eq s i (l.comp r), properPull_eq s i r, properPull_eq s i l,
    Extension.pullBy_comp]

end Betti
end StackMHS
