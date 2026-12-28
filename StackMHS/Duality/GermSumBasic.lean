module

public import StackMHS.Betti.Singular.ZoneLocal
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Rational singular cochains modulo equality of germs

The support of a cochain is the closed set on which its germ is
nonzero. Taking a differential can only decrease this support, and
pullback carries it into the inverse image of the original support.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {i j : ℤ}

abbrev cochains (X : Type) [TopologicalSpace X] := Zone.cx ℚ (1 : Zone X)

abbrev eval (x : X) : cochains X ⟶ₖ Zone.stalk ℚ x :=
  Zone.atPt (r := (1 : Zone X)) (show x ∈ (1 : Zone X).dom from trivial)

abbrev pull (f : C(E,X)) : cochains X ⟶ₖ cochains E :=
  Zone.pullZ f (Zone.preOne f)

theorem ext {c d : (cochains X).E i} (h : ∀ x, (eval x).f i c = (eval x).f i d) :
    c = d :=
  Zone.at_ext fun x _ => h x

theorem eval_surjective (x : X) : Function.Surjective ((eval x).f i) := by
  intro t
  obtain ⟨a, rfl⟩ := Test.surjective_germ (X := Test.all X) t
  exact ⟨(Zone.toAll ℚ X).f i a, rfl⟩

theorem eventually_eval_eq {x : X} {c d : (cochains X).E i}
    (h : (eval x).f i c = (eval x).f i d) :
    ∀ᶠ y in 𝓝 x, (eval y).f i c = (eval y).f i d :=
  (Zone.at_eventually h).mono fun _ hy => hy trivial

/-- Patch a locally represented family of rational cochain germs. -/
theorem exists_of_local [MetrizableSpace X] (s : ∀ x : X, (Zone.stalk ℚ x).E i)
    (loc : ∀ x : X, ∃ c : (cochains X).E i, ∀ᶠ y in 𝓝 x, (eval y).f i c = s y) :
    ∃ c : (cochains X).E i, ∀ x, (eval x).f i c = s x := by
  obtain ⟨a, ha⟩ := Zone.patch (U := Set.univ) (.id X) .id s (by
    intro x _
    obtain ⟨c, hc⟩ := loc x
    obtain ⟨b, rfl⟩ := Zone.toAll_surj c
    exact ⟨b, hc.mono fun _ h _ => h⟩)
  exact ⟨(Zone.toAll ℚ X).f i a, fun x => ha x trivial⟩

@[simp] theorem pull_id : pull (.id X) = Cx.Hom.id _ := Zone.pullZ_id

theorem pull_comp (g : C(X,Y)) (f : C(E,X)) :
    pull (g.comp f) = (pull f).comp (pull g) :=
  (Zone.pullZ_comp _ _ _ _).symm

@[simp] theorem pull_comp_apply (g : C(X,Y)) (f : C(E,X)) (c : (cochains Y).E i) :
    (pull (g.comp f)).f i c = (pull f).f i ((pull g).f i c) := by
  rw [pull_comp]
  rfl

theorem eval_pull (f : C(E,X)) (c : (cochains X).E i) (e : E) :
    (eval e).f i ((pull f).f i c) =
      (Zone.stalkPull f e).f i ((eval (f e)).f i c) :=
  Zone.at_pullZ f (Zone.preOne f) _ c

/-- The actual closed support of a germ cochain. -/
def support (c : (cochains X).E i) : Set X := {x | (eval x).f i c ≠ 0}

@[simp] theorem mem_support (c : (cochains X).E i) (x : X) :
    x ∈ support c ↔ (eval x).f i c ≠ 0 := Iff.rfl

@[simp] theorem notMem_support (c : (cochains X).E i) (x : X) :
    x ∉ support c ↔ (eval x).f i c = 0 := not_not

theorem isClosed_support (c : (cochains X).E i) : IsClosed (support c) := by
  obtain ⟨a, rfl⟩ := Zone.toAll_surj c
  exact (Zone.isOpen_germ_zero a).isClosed_compl

@[simp] theorem support_zero : support (0 : (cochains X).E i) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x => (notMem_support _ x).mpr (map_zero _)

theorem support_add (c d : (cochains X).E i) :
    support (c + d) ⊆ support c ∪ support d := by
  intro x
  contrapose
  simp only [mem_union, not_or, notMem_support]
  rintro ⟨h, k⟩
  rw [map_add, h, k, add_zero]

theorem support_d (c : (cochains X).E i) (h : i+1=j) :
    support ((cochains X).d h c) ⊆ support c := by
  intro x
  contrapose
  simp only [notMem_support]
  intro h
  rw [← Cx.Hom.comm, h, map_zero]

theorem support_pull (f : C(E,X)) (c : (cochains X).E i) :
    support ((pull f).f i c) ⊆ f ⁻¹' support c := by
  intro e
  contrapose
  simp only [mem_preimage, notMem_support]
  intro h
  rw [eval_pull, h, map_zero]

end StackMHS.Betti.GermSum
