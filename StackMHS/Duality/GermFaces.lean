module

public import StackMHS.Duality.GermCutoff
public import StackMHS.Duality.GermComparison
public import StackMHS.Betti.FiniteTransferScheme
public import StackMHS.Descent.RelativeVertices
public import StackMHS.Betti.Finiteness

/-!
# Transport of a rational cutoff through the faces of an étale nerve
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.RelativeVertices
open scoped Simplicial

namespace StackMHS.Betti.GermSum

variable {S : Scheme.{0}} (s : S.pt ℂ) (Y : SimplicialObject (SFT S))

/-- The totalization and the horizontal differential ignore the augmentation. -/
abbrev augment : SimplicialObject.Augmented (SFT S) where
  left := Y
  right := SFT.base S
  hom := { app := fun _ => (SFT.isTerminal S).from _
           naturality := fun _ _ _ => (SFT.isTerminal S).hom_ext _ _ }

abbrev level (p : ℕ) := (Y _⦋p⦌).pt s
abbrev face {p : ℕ} (i : Fin (p+2)) : C(level s Y (p+1),level s Y p) := (Y.δ i).an s
abbrev drop (p : ℕ) := face s Y (0 : Fin (p+2))
abbrev tip := face s Y (1 : Fin 2)
abbrev firstVertex (p : ℕ) := (vertex Y (0 : Fin (p+2))).an s


theorem firstVertex_zero : firstVertex s Y 0 = tip s Y := by
  have e : vertex Y (0 : Fin 2) = Y.δ (1 : Fin 2) := by
    unfold vertex SimplicialObject.δ
    congr 2
    ext i
    fin_cases i
    rfl
  rw [firstVertex, e]

theorem firstVertex_succ {p : ℕ} (i : Fin (p+2)) :
    (firstVertex s Y p).comp (face s Y i.succ) = firstVertex s Y (p+1) := by
  have e : Y.δ i.succ ≫ vertex Y (0 : Fin (p+2)) = vertex Y (0 : Fin (p+3)) := by
    unfold SimplicialObject.δ
    rw [map_vertex]
    exact congrArg (vertex Y) (Fin.succ_succAbove_zero i)
  rw [firstVertex, face, ← SFT.comp_an, e]

/-- These are the face properties of any groupoid with étale source.
There is no properness requirement on any face. -/
structure Faces : Prop where
  etale (p : ℕ) : Etale (Y.δ (0 : Fin (p+2))).hom
  cartesian {p : ℕ} (i : Fin (p+2)) : IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i)

variable {Y} (h : Faces Y)

theorem Faces.localHomeo (h : Faces Y) (p : ℕ) : IsLocalHomeomorph (drop s Y p) := by
  have := h.etale p
  exact (Y.δ (0 : Fin (p+2))).hom.isLocalHomeomorph_an (s := s) (Y.δ _).over

theorem Faces.comm (h : Faces Y) {p : ℕ} (i : Fin (p+2)) (b : level s Y (p+2)) :
    drop s Y p (face s Y i.succ b) = face s Y i (drop s Y (p+1) b) :=
  DFunLike.congr_fun (SFT.an_comm s (h.cartesian i).w) b

theorem Faces.lift (h : Faces Y) {p : ℕ} (i : Fin (p+2)) (e y : level s Y (p+1))
    (he : drop s Y p e = face s Y i y) :
    ∃! b, face s Y i.succ b = e ∧ drop s Y (p+1) b = y :=
  FiniteTransfer.cart s (h.cartesian i) y e he

instance level_metrizable (Y : SimplicialObject (SFT S)) (p : ℕ) :
    MetrizableSpace (level s Y p) :=
  (OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled.regular _ s).metrizable

theorem push_congr {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [MetrizableSpace X] (f : C(E,X)) (hf : IsLocalHomeomorph f)
    {q : ℤ} {c d : (cochains E).E q} {hc : ProperSupport f c} {hd : ProperSupport f d}
    (e : c = d) : push f hf c hc = push f hf d hd := by subst d; rfl

variable {s} {p : ℕ} {q : ℤ}

theorem Faces.proper_later (h : Faces Y) (i : Fin (p+2))
    {c : (cochains (level s Y (p+1))).E q} (hc : ProperSupport (drop s Y p) c) :
    ProperSupport (drop s Y (p+1)) ((pull (face s Y i.succ)).f q c) :=
  properSupport_pull _ (h.localHomeo s _) _ (h.localHomeo s _) _ _
    (h.comm s i) (h.lift s i) hc

theorem Faces.sum_later (h : Faces Y) (i : Fin (p+2))
    {c : (cochains (level s Y (p+1))).E q} (hc : ProperSupport (drop s Y p) c) :
    (pull (face s Y i)).f q (push _ (h.localHomeo s p) c hc) =
      push _ (h.localHomeo s (p+1)) _ (h.proper_later i hc) :=
  pull_push _ (h.localHomeo s _) _ (h.localHomeo s _) _ _
    (h.comm s i) (h.lift s i) c hc

variable (s Y)

/-- The same weight evaluated at vertex zero in every positive degree. -/
abbrev along (p : ℕ) (c : (cochains (level s Y 0)).E 0) :=
  (pull (firstVertex s Y p)).f 0 c

theorem along_zero (c : (cochains (level s Y 0)).E 0) :
    along s Y 0 c = (pull (tip s Y)).f 0 c := by rw [along, firstVertex_zero]

theorem along_succ (i : Fin (p+2)) (c : (cochains (level s Y 0)).E 0) :
    (pull (face s Y i.succ)).f 0 (along s Y p c) = along s Y (p+1) c := by
  rw [along, ← pull_comp_apply, firstVertex_succ]

variable {s Y} {c : (cochains (level s Y 0)).E 0}
    (hc : ProperSupport (drop s Y 0) (along s Y 0 c))

include h hc in
theorem along_proper (p : ℕ) : ProperSupport (drop s Y p) (along s Y p c) := by
  induction p with
  | zero => exact hc
  | succ p ih =>
    rw [← along_succ s Y (0 : Fin (p+2))]
    exact h.proper_later _ ih

def sumAlong (h : Faces Y) {c : (cochains (level s Y 0)).E 0}
    (hc : ProperSupport (drop s Y 0) (along s Y 0 c)) (p : ℕ) :=
  push _ (h.localHomeo s p) _ (along_proper h hc p)

theorem pull_sumAlong (i : Fin (p+2)) :
    (pull (face s Y i)).f 0 (sumAlong h hc p) = sumAlong h hc (p+1) := by
  rw [sumAlong, h.sum_later]
  exact push_congr _ _ (along_succ s Y i c)

theorem sumAlong_invariant :
    (pull (drop s Y 0)).f 0 (sumAlong h hc 0) =
    (pull (tip s Y)).f 0 (sumAlong h hc 0) :=
  (pull_sumAlong h hc (0 : Fin 2)).trans (pull_sumAlong h hc (1 : Fin 2)).symm

theorem sumAlong_one (hone : sumAlong h hc 0 = weight (fun _ => 1)) (p : ℕ) :
    sumAlong h hc p = weight (fun _ => 1) := by
  induction p with
  | zero => exact hone
  | succ p ih =>
    rw [← pull_sumAlong h hc (0 : Fin (p+2)), ih, pull_weight]
    rfl

end StackMHS.Betti.GermSum
