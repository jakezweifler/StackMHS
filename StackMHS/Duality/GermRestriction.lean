module

public import StackMHS.Duality.GermContraction

/-!
# Restricting the cutoff to a cartesian subdiagram

This applies to an invariant open or closed subspace. In particular
the complement does not have to have a compact orbit space.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent
open scoped Simplicial

namespace StackMHS.Betti.GermSum

variable {S : Scheme.{0}} {s : S.pt ℂ} {X Y : SimplicialObject (SFT S)}
    {f : X ⟶ Y} (h : Faces Y)

def IsCartesian (f : X ⟶ Y) : Prop :=
  ∀ {i j : SimplexCategoryᵒᵖ} (a : i ⟶ j),
    IsPullback (f.app i) (X.map a) (Y.map a) (f.app j)

variable (hf : IsCartesian f)

theorem IsCartesian.face_square (hf : IsCartesian f) {p : ℕ} (i : Fin (p+2)) :
    IsPullback (f.app (op ⦋p+1⦌)) (X.δ i) (Y.δ i) (f.app (op ⦋p⦌)) :=
  hf (SimplexCategory.δ i).op

include h hf in
theorem Faces.restrict : Faces X where
  etale p := by
    have := h.etale p
    exact MorphismProperty.of_isPullback (P := @Etale)
      (SFT.isPullback_hom (hf.face_square (0 : Fin (p+2)))) inferInstance
  cartesian {p} i := by
    refine IsPullback.of_right ?_ (X.δ_comp_δ (Fin.zero_le i)) (hf.face_square (0 : Fin (p+2)))
    rw [← (hf.face_square i.succ).w, ← (hf.face_square i).w]
    exact (hf.face_square (0 : Fin (p+3))).paste_horiz (h.cartesian i)

abbrev atLevel (s : S.pt ℂ) (f : X ⟶ Y) (p : ℕ) := (f.app (op ⦋p⦌)).an s

theorem along_naturality (s : S.pt ℂ) (f : X ⟶ Y) (p : ℕ)
    (c : (cochains (level s Y 0)).E 0) :
    (pull (atLevel s f (p+1))).f 0 (along s Y p c) =
      along s X p ((pull (atLevel s f 0)).f 0 c) := by
  rw [along, along, ← pull_comp_apply, ← pull_comp_apply]
  exact congrArg (fun a => (pull a).f 0 c)
    (SFT.an_comm s (RelativeVertices.vertex_naturality f (0 : Fin (p+2)))).symm

theorem Normalized.restrict {h : Faces Y} {c : (cochains (level s Y 0)).E 0}
    (hn : Normalized s h c) (hf : IsCartesian f) :
    Normalized s (h.restrict hf) ((pull (atLevel s f 0)).f 0 c) := by
  obtain ⟨hc, hone⟩ := hn
  have sq := hf.face_square (0 : Fin 2)
  have w := fun x => DFunLike.congr_fun (SFT.an_comm s sq.w) x
  have pb := fun e y he => FiniteTransfer.cart s sq y e he
  have hd := properSupport_pull _ (h.localHomeo s 0) _
    ((h.restrict hf).localHomeo s 0) (atLevel s f 1) (atLevel s f 0) w pb hc
  refine ⟨by rwa [← along_naturality], ?_⟩
  have e := pull_push _ (h.localHomeo s 0) _ ((h.restrict hf).localHomeo s 0)
    (atLevel s f 1) (atLevel s f 0) w pb _ hc
  change (pull _).f 0 (sumAlong h hc 0) = _ at e
  rw [hone, pull_weight] at e
  refine Eq.trans ?_ e.symm
  exact push_congr _ _ (along_naturality s f 0 c).symm

end StackMHS.Betti.GermSum
