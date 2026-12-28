module

public import StackMHS.Duality.GermRestriction
public import StackMHS.Duality.GermSections

/-!
# A support-preserving projection in each cochain degree

Averaging after pulling to the opposite endpoint yields an invariant
cochain. This projection commutes with restriction to cartesian
subdiagrams. It is used to lift invariant cochains and split supports.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum

open Sections

variable {S : Scheme.{0}} {s : S.pt ℂ} {X Y : SimplicialObject (SFT S)}
    {h : Faces Y} {c : (cochains (level s Y 0)).E 0} {i : ℤ}

theorem sum_fixed (h : Faces Y)
    {a : (cochains (level s Y 0)).E i}
    (hp : ProperSupport (drop s Y 0) ((pull (tip s Y)).f i a)) :
    push _ (h.localHomeo s 0) _ hp ∈ fixed (drop s Y 0) (tip s Y) i := by
  rw [mem_fixed]
  refine (h.sum_later (0 : Fin 2) hp).trans (Eq.trans ?_ (h.sum_later (1 : Fin 2) hp).symm)
  apply push_congr
  rw [← pull_comp_apply, ← pull_comp_apply, ← firstVertex_zero, firstVertex_succ,
    firstVertex_succ]

def project (hn : Normalized s h c) (i : ℤ) :
    (cochains (level s Y 0)).E i →+ (cochains (level s Y 0)).E i :=
  (average _ (h.localHomeo s 0) _ hn.choose i).comp ((pull (tip s Y)).f i)

theorem project_fixed (hn : Normalized s h c) (a : (cochains (level s Y 0)).E i) :
    project hn i a ∈ fixed (drop s Y 0) (tip s Y) i := by
  have e : act (along s Y 0 c) ((pull (tip s Y)).f i a) =
      (pull (tip s Y)).f i (act c a) := by rw [pull_act, along_zero]
  have hp : ProperSupport (drop s Y 0) ((pull (tip s Y)).f i (act c a)) := by
    rw [← e]
    exact properSupport_of_subset _ hn.choose (support_act _ _)
  have he : project hn i a = push _ (h.localHomeo s 0) _ hp :=
    push_congr _ _ (hc := properSupport_of_subset _ hn.choose (support_act _ _)) e
  rw [he]
  exact sum_fixed h hp

theorem project_id (hn : Normalized s h c) {a : (cochains (level s Y 0)).E i}
    (ha : a ∈ fixed (drop s Y 0) (tip s Y) i) : project hn i a = a := by
  rw [project, AddMonoidHom.comp_apply, ← (mem_fixed _ _ _).mp ha]
  exact average_pull _ _ _ _ hn.choose_spec a

theorem support_project (hn : Normalized s h c) {a : (cochains (level s Y 0)).E i}
    {V : Set (level s Y 0)} (hv : ∀ r, tip s Y r ∈ V → drop s Y 0 r ∈ V)
    (ha : support a ⊆ V) : support (project hn i a) ⊆ V := by
  let b := (pull (tip s Y)).f i a
  have hp := properSupport_of_subset _ hn.choose (support_act (along s Y 0 c) b)
  apply (support_push _ (h.localHomeo s 0) _ hp).trans
  rintro _ ⟨r, hr, rfl⟩
  exact hv r (ha (support_pull (tip s Y) a (support_act_right _ b hr)))

theorem project_naturality {f : X ⟶ Y} (hf : IsCartesian f) (hn : Normalized s h c)
    (a : (cochains (level s Y 0)).E i) :
    (pull (atLevel s f 0)).f i (project hn i a) =
      project (hn.restrict hf) i ((pull (atLevel s f 0)).f i a) := by
  have sq := hf.face_square (0 : Fin 2)
  have w := fun x => DFunLike.congr_fun (SFT.an_comm s sq.w) x
  have pb := fun e y he => FiniteTransfer.cart s sq y e he
  have e : (pull (tip s X)).f i ((pull (atLevel s f 0)).f i a) =
      (pull (atLevel s f 1)).f i ((pull (tip s Y)).f i a) := by
    rw [← pull_comp_apply, ← pull_comp_apply]
    exact congrArg (fun k => (pull k).f i a)
      (SFT.an_comm s (hf.face_square (1 : Fin 2)).w).symm
  rw [project, project, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]
  exact (average_square _ _ _ hn.choose _ _ (atLevel s f 1) (atLevel s f 0)
    w pb _ _ (along_naturality s f 0 c) _).symm

end StackMHS.Betti.GermSum
