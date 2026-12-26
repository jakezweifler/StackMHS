module

public import StackMHS.Betti.Singular.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Finite covers and lifts of singular simplices

For a finite covering the possible lifts of a singular simplex form a
finite set. Evaluation at any chosen point identifies the lifts with
the fiber at that point. Consequently restriction along any continuous
map of simplices is a bijection on lift sets, as is base change along a
cartesian square. The fiber cardinality can vary over the base.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

variable {E X A B : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B]

/-- A local covering with finite, possibly empty fibers. -/
structure FiniteCover (p : C(E,X)) : Prop where
  covering : IsCoveringMap p
  finite (x : X) : (p ⁻¹' {x}).Finite

namespace FiniteCover

variable {p : C(E,X)} {n m : ℕ}

/-- A proper local homeomorphism is a finite covering. -/
theorem of_proper [T2Space E] (hp : IsProperMap p) (hl : IsLocalHomeomorph p) :
    FiniteCover p := by
  have h (x : X) : (p ⁻¹' {x}).Finite := by
    refine (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph p subset_rfl ?_)
    intro e _
    obtain ⟨φ,hφ,hpφ⟩ := hl e
    exact ⟨φ,hφ,hpφ.symm⟩
  refine ⟨isCoveringMap_iff_isCoveringMapOn_univ.mpr ?_, h⟩
  exact hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => h x)
    (by simpa [← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ])

/-- All lifts of σ through p. -/
abbrev Lift (p : C(E,X)) (σ : C(simplex n,X)) := {τ : C(simplex n,E) // p.comp τ = σ}

variable (hp : FiniteCover p) (σ : C(simplex n,X))

/-- Choosing a point of a simplex identifies lifts with a single fiber. -/
def evalEquiv (hp : FiniteCover p) (σ : C(simplex n,X)) (a : simplex n) :
    Lift p σ ≃ (p ⁻¹' {σ a}) := by
  have hc := BarycentricSimplex.convex (Fin (n + 1))
  have : ContractibleSpace (simplex n) := hc.contractibleSpace ⟨a.val,a.property⟩
  have : LocallyPathConnectedSpace (simplex n) := Convex.locallyPathConnectedSpace _ hc
  let f : Lift p σ → (p ⁻¹' {σ a}) := fun u =>
    ⟨u.val a,congrArg (fun t : C(simplex n,X) => t a) u.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    have he : u.val a = v.val a := congrArg Subtype.val h
    apply Subtype.ext
    have h0 : p (u.val a) = σ a := (f u).property
    apply (hp.covering.existsUnique_continuousMap_lifts σ a _ h0).unique
    · exact ⟨rfl,congrArg DFunLike.coe u.property⟩
    · exact ⟨he.symm,congrArg DFunLike.coe v.property⟩
  · intro e
    obtain ⟨u,⟨hu,he⟩,_⟩ := hp.covering.existsUnique_continuousMap_lifts σ a _ e.property
    exact ⟨⟨u,ContinuousMap.ext (congrFun he)⟩, Subtype.ext hu⟩

@[simp] theorem evalEquiv_apply (a : simplex n) (u : Lift p σ) :
    (evalEquiv hp σ a u).val = u.val a := rfl

include hp in
theorem finite_lifts : Finite (Lift p σ) :=
  have := (hp.finite (σ (vertex 0))).to_subtype
  Finite.of_equiv _ (evalEquiv hp σ (vertex 0)).symm

include hp in
theorem nonempty_lifts (hs : Function.Surjective p) : Nonempty (Lift p σ) := by
  obtain ⟨e,he⟩ := hs (σ (vertex 0))
  exact ⟨(evalEquiv hp σ (vertex 0)).symm ⟨e,he⟩⟩

/-- A lift over the small simplex extends uniquely to a lift of σ.
No injectivity or surjectivity of the simplex map is needed. -/
def precompEquiv (hp : FiniteCover p) (σ : C(simplex n,X)) (f : C(simplex m,simplex n)) :
    Lift p σ ≃ Lift p (σ.comp f) :=
  (evalEquiv hp σ (f (vertex 0))).trans (evalEquiv hp (σ.comp f) (vertex 0)).symm

@[simp] theorem precompEquiv_apply (f : C(simplex m,simplex n)) (u : Lift p σ) :
    (precompEquiv hp σ f u).val = u.val.comp f := by
  let t : Lift p (σ.comp f) := ⟨u.val.comp f, by rw [← ContinuousMap.comp_assoc, u.property]⟩
  suffices precompEquiv hp σ f u = t from congrArg Subtype.val this
  apply (evalEquiv hp (σ.comp f) (vertex 0)).injective
  rw [precompEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

section BaseChange

variable {q : C(A,B)} (f : C(A,E)) (g : C(B,X))
  (comm : p.comp f = g.comp q)
  (cart : ∀ (b : B) (e : E), p e = g b → ∃! a : A, f a = e ∧ q a = b)

include comm cart in
/-- Cartesian squares give bijections on fibers. -/
def fiberEquiv (b : B) : (q ⁻¹' {b}) ≃ (p ⁻¹' {g b}) := by
  let k : (q ⁻¹' {b}) → (p ⁻¹' {g b}) := fun a => ⟨f a, by
    change p (f a.val) = g b
    exact (congrArg (fun t : C(A,X) => t a.val) comm).trans
      (congrArg g (show q a.val = b from a.property))⟩
  refine Equiv.ofBijective k ⟨?_,?_⟩
  · intro a a' e
    have he : f a.val = f a'.val := congrArg Subtype.val e
    exact Subtype.ext ((cart b _ (k a).property).unique
      ⟨rfl,a.property⟩ ⟨he.symm,a'.property⟩)
  · intro e
    obtain ⟨a,⟨he,hb⟩,_⟩ := cart b _ e.property
    exact ⟨⟨a,hb⟩,Subtype.ext he⟩

include comm cart in
/-- Cartesian change of base transports lifts of simplices. -/
def baseChangeEquiv (hp : FiniteCover p) (hq : FiniteCover q) (τ : C(simplex n,B)) :
    Lift q τ ≃ Lift p (g.comp τ) :=
  ((evalEquiv hq τ (vertex 0)).trans (fiberEquiv f g comm cart (τ (vertex 0)))).trans
    (evalEquiv hp (g.comp τ) (vertex 0)).symm

@[simp] theorem baseChangeEquiv_apply (hq : FiniteCover q) (τ : C(simplex n,B)) (u : Lift q τ) :
    (baseChangeEquiv f g comm cart hp hq τ u).val = f.comp u.val := by
  let t : Lift p (g.comp τ) := ⟨f.comp u.val, by
    rw [← ContinuousMap.comp_assoc, comm, ContinuousMap.comp_assoc, u.property]⟩
  suffices baseChangeEquiv f g comm cart hp hq τ u = t from congrArg Subtype.val this
  apply (evalEquiv hp (g.comp τ) (vertex 0)).injective
  rw [baseChangeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end BaseChange
end FiniteCover
end StackMHS.Betti
