module

public import StackMHS.Hodge.ComponentEqualizerRow
public import StackMHS.Hodge.ComponentEqualizerFace
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Separation.Basic

/-!
# Čech descent in degree zero for simplicial complex schemes

The first two Čech levels suffice to compute functions on the components
of the base. On schemes this uses that a proper surjection is a quotient
map and the connected components of an SFT scheme form a finite discrete
space. A simplicial relation on the base can be checked after lifting its
arrows to degree one of the cover.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Topology
open StackMHS.Descent
open scoped Simplicial

namespace StackMHS.Betti.ComponentEqualizer

private theorem discreteComponents (A : SchFT ℂ) : DiscreteTopology (ConnectedComponents A.X) := by
  have : Finite (ConnectedComponents A.X) := Finite.of_surjective _ (complexComponents A).surjective
  have : T1Space (ConnectedComponents A.X) := by
    constructor
    intro a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  infer_instance

/-- Descent on a single scheme for a closed surjective map. -/
theorem descend {A B E : SchFT ℂ} (p : A ⟶ B) {f g : E ⟶ A}
    (sq : IsPullback f g p p) (hc : IsClosedMap p.hom) (hs : Function.Surjective p.hom)
    (u : ConnectedComponents A.X → ℚ)
    (he : ∀ x, u (onComponents f x) = u (onComponents g x)) :
    ∃ a : ConnectedComponents B.X → ℚ, ∀ x, a (onComponents p x) = u x := by
  let : TopologicalSpace ℚ := ⊥
  let : DiscreteTopology ℚ := ⟨rfl⟩
  have := discreteComponents A
  let q : C(A.X, B.X) := ⟨p.hom, p.hom.continuous⟩
  have hq : IsQuotientMap q := hc.isQuotientMap p.hom.continuous hs
  let w : C(A.X, ℚ) := ⟨u ∘ ConnectedComponents.mk,
    (continuous_of_discreteTopology (f := u)).comp ConnectedComponents.continuous_coe⟩
  have hw : Function.FactorsThrough w q := by
    intro a b h
    obtain ⟨z, ha, hb⟩ := Scheme.exists_preimage_of_isPullback (SFT.isPullback_hom sq) a b h
    exact (congrArg w ha.symm).trans ((he (.mk z)).trans (congrArg w hb))
  refine ⟨(hq.lift w hw).continuous.connectedComponentsLift, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  exact DFunLike.congr_fun (hq.lift_comp w hw) x

section Simplicial

variable {E X Z : SimplicialObject (SchFT ℂ)} (v : X ⟶ Z)

theorem map_surjective (hs : Function.Surjective (v.app (op ⦋0⦌)).hom) :
    Function.Surjective (map v) := by
  intro z
  obtain ⟨u, rfl⟩ := mk_surjective Z z
  obtain ⟨x, rfl⟩ := (v.app (op ⦋0⦌)).hom.continuous.connectedComponentsMap_surjective hs u
  exact ⟨mk X x, rfl⟩

/-- Functions matching on the kernel pair in degree zero descend,
provided the arrow scheme of the base is also covered. -/
theorem descend_simplicial (f g : E ⟶ X)
    (sq : IsPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌))
      (v.app (op ⦋0⦌)) (v.app (op ⦋0⦌)))
    (hc : IsClosedMap (v.app (op ⦋0⦌)).hom)
    (hs : Function.Surjective (v.app (op ⦋0⦌)).hom)
    (ht : Function.Surjective (v.app (op ⦋1⦌)).hom)
    (u : components X → ℚ) (he : ∀ x, u (map f x) = u (map g x)) :
    ∃ b : components Z → ℚ, b ∘ map v = u := by
  obtain ⟨a, ha⟩ := descend _ sq hc hs (u ∘ mk X) (fun x => he (mk E x))
  have h : a ∘ onComponents (Z.δ (0 : Fin 2)) = a ∘ onComponents (Z.δ (1 : Fin 2)) := by
    funext z
    obtain ⟨x, rfl⟩ := (v.app (op ⦋1⦌)).hom.continuous.connectedComponentsMap_surjective ht z
    have hn (i : Fin 2) : X.δ i ≫ v.app (op ⦋0⦌) = v.app (op ⦋1⦌) ≫ Z.δ i :=
      v.naturality (SimplexCategory.δ i).op
    change a (onComponents (Z.δ 0) (onComponents (v.app (op ⦋1⦌)) x)) =
      a (onComponents (Z.δ 1) (onComponents (v.app (op ⦋1⦌)) x))
    rw [← onComponents_comp, ← onComponents_comp, ← hn, ← hn,
      onComponents_comp, onComponents_comp, ha, ha]
    exact congrArg u (condition X x)
  refine ⟨Function.Coequalizer.desc _ _ a h, ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := mk_surjective X y
  exact ha x

end Simplicial

variable (p : SimplicialObject (Arrow (SchFT ℂ)))

/-- Outer Čech direction and inner original simplicial direction. -/
abbrev resolution : SimplicialObject (SimplicialObject (SchFT ℂ)) := (p ⋙ SimplicialObject.cechNerve).flip

/-- The degree-zero augmentation of the simplicial Čech resolution. -/
def base : (resolution p) _⦋0⦌ ⟶ p ⋙ Arrow.rightFunc where
  app i := CechBaseChange.base (p.obj i).hom (op ⦋0⦌)
  naturality _ _ _ := WidePullback.lift_base _ _ _ _

theorem base_condition :
    (resolution p).δ (0 : Fin 2) ≫ base p = (resolution p).δ 1 ≫ base p := by
  ext j : 1
  exact (CechBaseChange.map_base (p.obj j).hom (SimplexCategory.δ (0 : Fin 2)).op).trans
    (CechBaseChange.map_base (p.obj j).hom (SimplexCategory.δ (1 : Fin 2)).op).symm

variable [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom]

theorem base_surjective (i : ℕ) : Function.Surjective ((base p).app (op ⦋i⦌)).hom := by
  change Function.Surjective (CechBaseChange.base (p _⦋i⦌).hom (op ⦋0⦌)).hom
  rw [← Weights.CechPower.zeroIso_base, SFT.comp_hom]
  exact (Scheme.Hom.surjective _)

/-- A levelwise surjection gives an injection on functions. -/
theorem base_injective : Function.Injective (functor.map (base p).op).hom :=
  (map_surjective (base p) (base_surjective p 0)).injective_comp_right

variable [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom]

omit [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom] in
theorem base_closed : IsClosedMap ((base p).app (op ⦋0⦌)).hom := by
  change IsClosedMap (CechBaseChange.base (p _⦋0⦌).hom (op ⦋0⦌)).hom
  rw [← Weights.CechPower.zeroIso_base, SFT.comp_hom]
  exact Scheme.Hom.isClosedMap _

/-- The augmented Čech complex is exact at the first column. -/
theorem base_exact : Function.Exact (functor.map (base p).op).hom
    ((cochains (resolution p)).d 0 1).hom := by
  intro u
  change components ((resolution p) _⦋0⦌) → ℚ at u
  have hd (x : components ((resolution p) _⦋1⦌)) :
      (((cochains (resolution p)).d 0 1).hom u : components ((resolution p) _⦋1⦌) → ℚ) x =
        u (map ((resolution p).δ (0 : Fin 2)) x) - u (map ((resolution p).δ (1 : Fin 2)) x) := by
    rw [cochains_d_apply (resolution p) 0]
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  constructor
  · intro h
    have he (x : components ((resolution p) _⦋1⦌)) :
        u (map ((resolution p).δ (0 : Fin 2)) x) = u (map ((resolution p).δ (1 : Fin 2)) x) := by
      exact sub_eq_zero.mp ((hd x).symm.trans (congrFun h x))
    exact descend_simplicial (base p) ((resolution p).δ 0) ((resolution p).δ 1)
      (Weights.CechPower.endpoint_square (p _⦋0⦌).hom)
      (base_closed p) (base_surjective p 0) (base_surjective p 1) u he
  · rintro ⟨a, rfl⟩
    funext x
    refine (hd x).trans (sub_eq_zero.mpr ?_)
    apply congrArg (a : components (p ⋙ Arrow.rightFunc) → ℚ)
    rw [← map_comp, ← map_comp]
    exact congrArg (map · x) (base_condition p)

end StackMHS.Betti.ComponentEqualizer
