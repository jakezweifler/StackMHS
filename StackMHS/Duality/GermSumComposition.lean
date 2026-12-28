module

public import StackMHS.Duality.GermSumDegreeZero

/-!
# Functoriality of properly supported germ sums

Properness for the composite gives properness at each intermediate step.
Enumerating the supported lifts of the composite by the corresponding
dependent sum of lifts proves the composition law in every degree.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {i : ℤ}

theorem properSupport_id (c : (cochains E).E i) : ProperSupport (.id E) c :=
  (isClosed_support c).isProperMap_subtypeVal

theorem push_id [MetrizableSpace E] (c : (cochains E).E i) :
    push (.id E) IsOpenEmbedding.id.isLocalHomeomorph c (properSupport_id c) = c := by
  apply ext
  intro x
  refine (eval_push_eq_sum _ _ _ _ x (fun _ : Unit => x) (fun _ => rfl)
    (Function.injective_of_subsingleton _) (fun e he _ => ⟨(),he.symm⟩) (fun _ => c)
    (fun _ => by rw [pull_id]; rfl)).trans ?_
  simp

variable (f : C(E,X)) (hf : IsLocalHomeomorph f) (g : C(X,Y)) (hg : IsLocalHomeomorph g)

theorem properSupport_left [T2Space X] {c : (cochains E).E i}
    (hp : ProperSupport (g.comp f) c) : ProperSupport f c :=
  isProperMap_of_comp_of_t2 (f.continuous.comp continuous_subtypeVal) g.continuous hp

theorem proper_image {S : Set E} (hp : IsProperMap (S.domRestrict (g.comp f))) :
    IsProperMap ((f '' S).domRestrict g) := by
  let p : S → (f '' S) := fun b => ⟨f b.val, Set.mem_image_of_mem f b.property⟩
  have h : Function.Surjective p := by
    rintro ⟨_, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  exact isProperMap_of_comp_of_surj ((f.continuous.comp continuous_subtypeVal).subtype_mk _)
    (g.continuous.comp continuous_subtypeVal) hp h

variable [T2Space E] [MetrizableSpace X] [MetrizableSpace Y]

omit [MetrizableSpace Y] in
theorem properSupport_push {c : (cochains E).E i} (hp : ProperSupport (g.comp f) c) :
    ProperSupport g (push f hf c (properSupport_left f g hp)) :=
  properSupport_of_subset g (proper_image f g hp) (support_push f hf c _)

/-- Push along the composite in one step or two. No properness of the
maps themselves, even over the image of the support, is required. -/
theorem push_comp (c : (cochains E).E i) (hp : ProperSupport (g.comp f) c) :
    push (g.comp f) (hg.comp hf) c hp =
      push g hg _ (properSupport_push f hf g hp) := by
  apply ext
  intro y
  let C := push f hf c (properSupport_left f g hp)
  let I := lifts g (f '' support c) y
  let J (a : I) := lifts f (support c) a.val
  have : Finite I := finite_lifts g hg (proper_image f g hp) y
  have : ∀ a : I, Finite (J a) :=
    fun a => finite_lifts f hf (properSupport_left f g hp) a.val
  let _ : Fintype I := Fintype.ofFinite I
  let _ : ∀ a : I, Fintype (J a) := fun a => Fintype.ofFinite (J a)
  let p (b : Σ a, J a) := b.2.val
  have pp (b : Σ a, J a) : (g.comp f) (p b) = y :=
    (congrArg g b.2.property.1).trans b.1.property.1
  have pi : Function.Injective p := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have h' : a = a' :=
      Subtype.ext (b.property.1.symm.trans ((congrArg f h).trans b'.property.1))
    subst a'
    exact congrArg (Sigma.mk a) (Subtype.ext h)
  have pc (e : E) (he : (g.comp f) e = y) (hc : e ∈ support c) : e ∈ Set.range p :=
    ⟨⟨⟨f e,he,Set.mem_image_of_mem f hc⟩,⟨e,rfl,hc⟩⟩,rfl⟩
  choose d hd using fun b : Σ a, J a => exists_pull (g.comp f) (hg.comp hf) (p b) c
  let u (a : I) := ∑ b : J a, d ⟨a,b⟩
  have hu (a : I) : (eval a.val).f i ((pull g).f i (u a)) = (eval a.val).f i C := by
    unfold u
    rw [map_sum]
    symm
    refine eval_push_eq_sum f hf c _ _ (fun b : J a => b.val)
      (fun b => b.property.1) Subtype.val_injective
      (fun e he hs => ⟨⟨e,he,hs⟩,rfl⟩) (fun b => (pull g).f i (d ⟨a,b⟩)) ?_
    intro b
    rw [← pull_comp_apply]
    exact (hd ⟨a,b⟩).self_of_nhds
  have h₁ := eval_push_eq_sum (g.comp f) (hg.comp hf) c hp y p pp pi pc d
    (fun b => (hd b).self_of_nhds)
  have h₂ := eval_push_eq_sum g hg C (properSupport_push f hf g hp) y (fun a : I => a.val)
    (fun a => a.property.1) Subtype.val_injective
    (fun x he hs => ⟨⟨x,he,support_push f hf c _ hs⟩,rfl⟩) u hu
  exact h₁.trans ((congrArg ((eval y).f i) (Fintype.sum_sigma d)).trans h₂.symm)

end StackMHS.Betti.GermSum
