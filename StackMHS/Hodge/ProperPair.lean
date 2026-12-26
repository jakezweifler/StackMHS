module

public import StackMHS.Geometry.ProperPair
public import StackMHS.Hodge.ProperPull

/-!
# Computing compact supports with any proper pair

Take the dense closure, use proper excision to pass to the given model,
and prove compatibility with proper maps. Every commutative square of
closed parts extending the given proper map on the opens induces the
same map after the canonical identifications.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS.ProperPair

open Betti Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V : SchFT K} (M : ProperPair U)

abbrev cohomology := (relativeFunctor s i).obj (op M.arrow)

/-- Proper excision removes all components lying entirely in the boundary. -/
instance denseMap_isIso : IsIso ((relativeFunctor s i).map M.denseMap.op) :=
  relativeProper_isIso s i M.dense.inclusion M.inclusion M.embedding M.denseMap.left
    M.denseMap.w M.excision M.preimage.le

def denseIso : M.cohomology s i ≅ M.dense.supported s i :=
  @asIso _ _ (M.cohomology s i) (M.dense.pair.cohomology s i)
    ((relativeFunctor s i).map (X := op M.arrow) (Y := op M.dense.pair.arrow) M.denseMap.op)
    (denseMap_isIso s i M)

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

def supportIso : compactSupport s i U ≅ M.cohomology s i :=
  compactSupportIso s i U M.dense ≪≫ (M.denseIso s i).symm

theorem supportIso_denseMap :
    (M.supportIso s i).hom ≫ (relativeFunctor s i).map M.denseMap.op =
      (compactSupportIso s i U M.dense).hom := by
  change ((compactSupportIso s i U M.dense).hom ≫ (M.denseIso s i).inv) ≫
    (M.denseIso s i).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {M : ProperPair U} {N : ProperPair V}
    (g : U ⟶ V) [IsProper g.hom] (f : M.arrow ⟶ N.arrow)
    (e : M.j ≫ f.right = g ≫ N.j)

include e in
@[reassoc] theorem supportIso_natural :
    properPull s i g ≫ (M.supportIso s i).hom =
      (N.supportIso s i).hom ≫ (relativeFunctor s i).map f.op := by
  apply (cancel_mono ((relativeFunctor s i).map M.denseMap.op)).mp
  let l := restrict g f.right e
  have eq : (relativeFunctor s i).map f.op ≫ (relativeFunctor s i).map M.denseMap.op =
      (relativeFunctor s i).map N.denseMap.op ≫ l.pull s i := by
    rw [← Functor.map_comp]
    change (relativeFunctor s i).map (M.denseMap ≫ f).op = _
    rw [← restrict_pair g f.right e f rfl]
    exact (relativeFunctor s i).map_comp N.denseMap.op l.pair.op
  rw [Category.assoc, Category.assoc (N.supportIso s i).hom, eq]
  exact (congrArg (properPull s i g ≫ ·) (M.supportIso_denseMap s i)).trans
    ((properPull_model s i l).trans
      ((congrArg (· ≫ l.pull s i) (N.supportIso_denseMap s i).symm).trans
        (Category.assoc _ _ _)))

theorem supportIso_compare (M N : ProperPair U) (f : M.arrow ⟶ N.arrow)
    (e : M.j ≫ f.right = N.j) :
    (N.supportIso s i).hom ≫ (relativeFunctor s i).map f.op = (M.supportIso s i).hom := by
  rw [← supportIso_natural s i (𝟙 U) f (e.trans (Category.id_comp _).symm),
    properPull_id, Category.id_comp]

@[simp] theorem supportIso_pair (A : Compactification U) :
    A.pair.supportIso s i = compactSupportIso s i U A := by
  apply Iso.ext
  let f : A.pair.dense ⟶ A := ⟨A.pair.embedding, A.pair.dense_embedding⟩
  have he : A.pair.denseMap = (pairFunctor U).map f := arrow_ext
    (M := A.pair.dense.pair) (N := A.pair) rfl
  have e : (relativeFunctor s i).map A.pair.denseMap.op = (pullIso s i f).hom := by
    rw [he]
    rfl
  apply (cancel_mono (pullIso s i f).hom).mp
  erw [← Iso.trans_hom (compactSupportIso s i U A), compactSupportIso_natural, ← e,
    supportIso_denseMap]

end StackMHS.ProperPair
