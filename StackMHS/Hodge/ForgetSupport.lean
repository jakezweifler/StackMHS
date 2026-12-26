module

public import StackMHS.Hodge.ProperPull

/-!
# Forgetting supports

The map H_c^i(U) → H^i(U) is the projection from the relative group
followed by restriction to U. It is independent of the compactification
and natural for proper pullback. For a proper scheme this is the canonical
isomorphism computed with the empty boundary.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS

open Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V W : SchFT K}

namespace Betti

@[simp] theorem singularPull_id (U : SchFT K) :
    singularPull s i (𝟙 U) = MHS.Hom.id _ := by
  apply MHS.Hom.ext
  rw [singularPull_toLinearMap, SFT.id_an, pullH_id]
  rfl

theorem singularPull_comp (g : U ⟶ V) (k : V ⟶ W) :
    singularPull s i (g ≫ k) = (singularPull s i g).comp (singularPull s i k) := by
  apply MHS.Hom.ext
  change _ = (singularPull s i g).toLinearMap ∘ₗ (singularPull s i k).toLinearMap
  simp only [singularPull_toLinearMap, SFT.comp_an, pullH_comp]

/-- The functor with values on actual singular groups. -/
def singularFunctor : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} where
  obj A := MHSCat.of (singularMHS s i A.unop)
  map g := MHSCat.ofHom (singularPull s i g.unop)
  map_id A := singularPull_id s i A.unop
  map_comp g k := singularPull_comp s i k.unop g.unop

end Betti

open Betti

namespace Compactification

/-- Project and restrict. -/
def forget (A : Compactification U) :
    A.supported s i ⟶ MHSCat.of (singularMHS s i U) :=
  MHSCat.ofHom (relativeProjection s i A.inclusion) ≫ MHSCat.ofHom (singularPull s i A.j)

theorem Extension.pull_forget {A : Compactification U} {B : Compactification V}
    {g : U ⟶ V} [IsProper g.hom] (l : Extension A B g) :
    l.pull s i ≫ A.forget s i = B.forget s i ≫ MHSCat.ofHom (singularPull s i g) := by
  have h : l.pull s i ≫ MHSCat.ofHom (relativeProjection s i A.inclusion) =
      MHSCat.ofHom (relativeProjection s i B.inclusion) ≫ MHSCat.ofHom (singularPull s i l.map) :=
    relativeProjection_natural s i _ _ l.map l.boundaryMap l.boundary_comm
  have e : MHSCat.ofHom (singularPull s i l.map) ≫ MHSCat.ofHom (singularPull s i A.j) =
      MHSCat.ofHom (singularPull s i B.j) ≫ MHSCat.ofHom (singularPull s i g) := by
    exact (singularPull_comp s i A.j l.map).symm.trans
      ((congrArg (singularPull s i) l.comm).trans (singularPull_comp s i g B.j))
  erw [forget, forget, ← Category.assoc, h, Category.assoc, e, Category.assoc]

theorem pullIso_forget {A B : Compactification U} (a : A ⟶ B) :
    (pullIso s i a).hom ≫ A.forget s i = B.forget s i := by
  have h := a.extension.pull_forget s i
  rw [singularPull_id] at h
  exact h.trans (Category.comp_id _)

theorem compare_forget (A B : Compactification U) :
    (Compactification.compare s i A B).hom ≫ B.forget s i = A.forget s i := by
  rw [← pullIso_forget s i (second A B), ← Category.assoc, ← Iso.trans_hom,
    compare_pullIso s i (first A B) (second A B), pullIso_forget]

end Compactification

namespace Betti

/-- The canonical map to ordinary cohomology. -/
def forgetSupport (U : SchFT K) [Nonempty (Compactification U)] :
    compactSupport s i U ⟶ MHSCat.of (singularMHS s i U) :=
  (Classical.arbitrary (Compactification U)).forget s i

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

theorem forgetSupport_model (A : Compactification U) :
    (compactSupportIso s i U A).hom ≫ A.forget s i = forgetSupport s i U :=
  compare_forget s i _ _

@[reassoc] theorem forgetSupport_natural (g : U ⟶ V) [IsProper g.hom] :
    properPull s i g ≫ forgetSupport s i U =
      forgetSupport s i V ≫ MHSCat.ofHom (singularPull s i g) := by
  let A := Classical.arbitrary (Compactification U)
  let B := Classical.arbitrary (Compactification V)
  let l := graphSecond A B g
  rw [← forgetSupport_model s i (graphClosure A B g), properPull_model_assoc s i l,
    l.pull_forget, ← Category.assoc, forgetSupport_model]

theorem forgetSupport_proper (U : SchFT K) [IsProper U.π] :
    @forgetSupport K _ _ s i U ⟨identity U⟩ = (properSupportIso s i U).hom := by
  let : Nonempty (Compactification U) := ⟨identity U⟩
  rw [← forgetSupport_model s i (identity U)]
  have e : (identity U).forget s i = (properPairIso s i U).hom := by
    unfold Compactification.forget
    erw [show (identity U).j = 𝟙 U from rfl, singularPull_id]
    exact Category.comp_id _
  rw [e]
  rfl

end Betti
end StackMHS
